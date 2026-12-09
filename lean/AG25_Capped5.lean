import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PEqualNP.Defs

namespace AG25.Capped5

open scoped BigOperators Classical

abbrev Ix := Fin 5 × Fin 5
abbrev V := EuclideanSpace ℝ (Ix ⊕ Unit)

def blockSum (x : Ix → ℝ) (a : Fin 5) : ℝ := ∑ b : Fin 5, x (a,b)
def total (x : Ix → ℝ) : ℝ := ∑ i, x i

noncomputable def embed : (Ix → ℝ) →ₗ[ℝ] V where
  toFun x := WithLp.toLp 2 (Sum.elim (fun i => x i - blockSum x i.1 / 5)
    (fun _ => Real.sqrt (1 / 2000 : ℝ) * total x))
  map_add' x y := by
    ext i
    cases i <;> simp [blockSum, total, Finset.sum_add_distrib] <;> ring
  map_smul' c x := by
    ext i
    cases i <;> simp [blockSum, total, ← Finset.mul_sum] <;> ring

set_option maxHeartbeats 1000000 in
theorem inner_embed (x y : Ix → ℝ) :
    inner ℝ (embed x) (embed y) =
      (∑ i, x i * y i) - (∑ a, blockSum x a * blockSum y a) / 5 +
        total x * total y / 2000 := by
  have hs : Real.sqrt (1 / 2000 : ℝ) * Real.sqrt (1 / 2000 : ℝ) = 1 / 2000 := by
    rw [Real.mul_self_sqrt (by norm_num)]
  calc
    _ = (∑ a : Fin 5, ∑ b : Fin 5,
          (x (a,b) - blockSum x a / 5) * (y (a,b) - blockSum y a / 5)) +
        (Real.sqrt (1 / 2000 : ℝ) * total x) * (Real.sqrt (1 / 2000 : ℝ) * total y) := by
      simp [PiLp.inner_apply, embed, Fintype.sum_sum_type, Fintype.sum_prod_type, mul_comm]
    _ = _ := by
      rw [show (Real.sqrt (1 / 2000 : ℝ) * total x) *
        (Real.sqrt (1 / 2000 : ℝ) * total y) = total x * total y / 2000 by
          calc
            _ = (Real.sqrt (1 / 2000 : ℝ) * Real.sqrt (1 / 2000 : ℝ)) * (total x * total y) := by ring
            _ = _ := by rw [hs]; ring]
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      change _ - (blockSum x a / 5) * blockSum y a -
        (blockSum x a * (blockSum y a / 5) - _) = _
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

theorem total_blocks (x : Ix → ℝ) : total x = ∑ a, blockSum x a := by
  simp [total, blockSum, Fintype.sum_prod_type]

theorem sum_sq_nonneg_terms {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) : (∑ i, x i ^ 2) ≤ (∑ i, x i) ^ 2 := by
  rw [pow_two, Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)) (hx i)

theorem embed_sq_le (z : Ix → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ‖embed z‖ ^ 2 ≤ (4 / 5 : ℝ) * (∑ i, z i ^ 2) + total z ^ 2 / 2000 := by
  rw [← real_inner_self_eq_norm_sq, inner_embed]
  have h : (∑ i, z i ^ 2) ≤ ∑ a, blockSum z a * blockSum z a := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum (fun a _ => ?_)
    simpa only [blockSum, pow_two] using sum_sq_nonneg_terms (fun b => z (a,b)) (fun b => hz (a,b))
  simpa only [pow_two] using (show (∑ i, z i * z i) -
      (∑ a, blockSum z a * blockSum z a) / 5 + total z * total z / 2000 ≤
      4 / 5 * (∑ i, z i * z i) + total z * total z / 2000 by
    simp only [pow_two] at h
    linarith)

def bit (b : Bool) : ℕ := if b then 1 else 0
def flag (B : Ix → Ix → Bool) (i : Ix) : Ix → ℝ := fun j => (bit (B i j) : ℝ)

def WellSpaced (B : Ix → Ix → Bool) : Prop :=
  (∀ i a, (∑ b : Fin 5, bit (B i (a,b))) = 4) ∧
  ∀ i k, (∑ j, bit (B i j) * bit (B k j)) =
    if i = k then 20 else if i.1 = k.1 then 15 else 16

theorem flag_blocks (B : Ix → Ix → Bool) (hB : WellSpaced B) (i : Ix) (a : Fin 5) :
    blockSum (flag B i) a = 4 := by
  unfold blockSum flag
  exact_mod_cast hB.1 i a

theorem flag_total (B : Ix → Ix → Bool) (hB : WellSpaced B) (i : Ix) :
    total (flag B i) = 20 := by
  rw [total_blocks]
  norm_num [flag_blocks B hB]

theorem gram (B : Ix → Ix → Bool) (hB : WellSpaced B) (i k : Ix) :
    inner ℝ (embed (flag B i)) (embed (flag B k)) =
      (if i = k then 5 else 0) - (if i.1 = k.1 then 1 else 0) + 1/5 := by
  rw [inner_embed, flag_total B hB, flag_total B hB]
  simp only [flag_blocks B hB, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h : (∑ j, flag B i j * flag B k j) =
      if i = k then (20 : ℝ) else if i.1 = k.1 then 15 else 16 := by
    unfold flag
    exact_mod_cast hB.2 i k
  rw [h]
  by_cases he : i = k
  · subst k
    norm_num
  · by_cases hg : i.1 = k.1 <;> simp [he, hg] <;> norm_num

theorem block_dot (a : Ix → ℝ) :
    (∑ i, ∑ j, if i.1 = j.1 then a i * a j else 0) =
      ∑ k, blockSum a k ^ 2 := by
  have h (i : Ix) : (∑ j : Ix, if i.1 = j.1 then a i * a j else 0) =
      a i * blockSum a i.1 := by
    rw [Fintype.sum_prod_type, blockSum, Finset.mul_sum]
    have h' (k : Fin 5) : (∑ b : Fin 5, if i.1 = k then a i * a (k,b) else 0) =
        if i.1 = k then ∑ b : Fin 5, a i * a (k,b) else 0 := by split <;> simp_all
    simp_rw [h']
    simp
  simp_rw [h]
  rw [Fintype.sum_prod_type]
  simp [blockSum, ← Finset.sum_mul, pow_two]

set_option maxHeartbeats 1000000 in
theorem frame_upper (B : Ix → Ix → Bool) (hB : WellSpaced B) (b : V) :
    (∑ i, inner ℝ (embed (flag B i)) b ^ 2) ≤ 5 * ‖b‖ ^ 2 := by
  let a : Ix → ℝ := fun i => inner ℝ (embed (flag B i)) b
  let v : V := ∑ i, a i • embed (flag B i)
  change (∑ i, a i ^ 2) ≤ 5 * ‖b‖ ^ 2
  have hv : ‖v‖ ^ 2 ≤ 5 * ∑ i, a i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have he : inner ℝ v v =
        5 * (∑ i, a i ^ 2) - (∑ k, blockSum a k ^ 2) + (total a)^2 / 5 := by
      dsimp only [v]
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, gram B hB]
      have hterm (i j : Ix) :
          a i * (a j * ((if j = i then 5 else 0) -
              (if j.1 = i.1 then 1 else 0) + 1 / 5)) =
          (if i = j then 5 * a i ^ 2 else 0) -
          (if i.1 = j.1 then a i * a j else 0) + a i * a j / 5 := by
        by_cases h : i = j
        · subst j
          simp <;> ring
        · by_cases h' : i.1 = j.1 <;> simp [h, h', Ne.symm h, eq_comm] <;> ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [block_dot]
      simp only [← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul, total, pow_two]
    rw [he]
    have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 5))
      (blockSum a) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hc
    rw [total_blocks]
    norm_num at hc
    linarith
  have hvb : inner ℝ v b = ∑ i, a i ^ 2 := by
    simp only [v, sum_inner, real_inner_smul_left, pow_two]
    rfl
  have hc := real_inner_mul_inner_self_le v b
  rw [hvb, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hc
  have hc' := hc.trans (mul_le_mul_of_nonneg_right hv (sq_nonneg _))
  have hn : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  nlinarith

set_option maxHeartbeats 1000000 in
theorem frame_lower (B : Ix → Ix → Bool) (hB : WellSpaced B)
    (U : Submodule ℝ V) (hd : Module.finrank ℝ U ≤ 13)
    (x : Ix → V) (hx : ∀ i, x i ∈ U) :
    (40 : ℝ) ≤ ∑ i, ‖embed (flag B i) - x i‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ U
  let v : Ix → V := fun i => embed (flag B i)
  have hpt (i : Ix) : (21 / 5 : ℝ) -
      (∑ j, inner ℝ (v i) (↑(b j) : V) ^ 2) ≤ ‖v i - x i‖ ^ 2 := by
    let p := U.starProjection (v i)
    have hp : p ∈ U := (U.orthogonalProjectionOnto (v i)).property
    have ho : inner ℝ (v i - p) p = 0 := U.starProjection_inner_eq_zero _ _ hp
    have hvp : inner ℝ (v i) p = ‖p‖ ^ 2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq] at ho
      linarith
    have hs : (∑ j, inner ℝ (v i) (↑(b j) : V) ^ 2) = ‖p‖ ^ 2 := by
      have hh := b.sum_sq_norm_inner_right (U.orthogonalProjectionOnto (v i))
      convert hh using 1
      apply Finset.sum_congr rfl
      intro j _
      rw [Real.norm_eq_abs, sq_abs]
      change inner ℝ (v i) (↑(b j) : V) ^ 2 = inner ℝ (↑(b j) : V) p ^ 2
      rw [show inner ℝ (↑(b j) : V) p = inner ℝ p (↑(b j) : V) from real_inner_comm _ _]
      have hh := U.starProjection_inner_eq_zero (v i) (↑(b j) : V) (b j).property
      rw [inner_sub_left] at hh
      rw [show inner ℝ (v i) (↑(b j) : V) = inner ℝ p (↑(b j) : V) by linarith]
      rfl
    have hn : ‖v i‖ ^ 2 = 21 / 5 := by
      change ‖embed (flag B i)‖ ^ 2 = _
      rw [← real_inner_self_eq_norm_sq, gram B hB]
      norm_num
    have he : ‖v i - p‖ ^ 2 = 21 / 5 - ‖p‖ ^ 2 := by
      rw [norm_sub_sq_real, hn, hvp]
      ring
    rw [hs, ← he]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [show ‖v i - p‖ = ⨅ y : U, ‖v i - (↑y : V)‖ from Submodule.starProjection_minimal _]
    exact ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; positivity⟩ (⟨x i, hx i⟩ : U)
  have hsub : (∑ i, ((21/5 : ℝ) - ∑ j, inner ℝ (v i) (↑(b j) : V) ^ 2)) ≤
      ∑ i, ‖v i - x i‖ ^ 2 := Finset.sum_le_sum (fun i _ => hpt i)
  rw [Finset.sum_sub_distrib, Finset.sum_comm (f := fun i j => inner ℝ (v i) (↑(b j) : V) ^ 2)] at hsub
  have hu : (∑ j, ∑ i, inner ℝ (v i) (↑(b j) : V) ^ 2) ≤
      ∑ j : Fin (Module.finrank ℝ U), (5 : ℝ) := by
    apply Finset.sum_le_sum
    intro j _
    have hb : ‖(↑(b j) : V)‖ = 1 := b.orthonormal.norm_eq_one j
    simpa [v, hb] using frame_upper B hB (↑(b j) : V)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod, nsmul_eq_mul] at hsub hu
  have hd' : (Module.finrank ℝ U : ℝ) ≤ 13 := by exact_mod_cast hd
  norm_num at hsub
  linarith

def denom (e q : ℕ) : ℕ := 8400 + 840 * e + 1600 * q + e * e

noncomputable def score (e q : ℕ) : ℝ :=
  (6720000 * (q : ℝ) - 84000 * (e : ℝ)^2) / denom e q / 1000

def scoreOK (e q : ℕ) (u : ℤ) : Bool :=
  decide (6720000 * (q : ℤ) - 84000 * (e : ℤ) * (e : ℤ) ≤ u * (denom e q : ℤ))

theorem denom_pos (e q : ℕ) : (0 : ℝ) < denom e q := by
  exact_mod_cast (show 0 < denom e q by unfold denom; omega)

theorem scoreOK_sound {e q : ℕ} {u : ℤ} (h : scoreOK e q u = true) :
    1000 * score e q ≤ u := by
  have hh := of_decide_eq_true h
  have hr : 6720000 * (q : ℝ) - 84000 * (e : ℝ) * (e : ℝ) ≤ (u : ℝ) * denom e q := by
    exact_mod_cast hh
  unfold score
  rw [show ∀ a : ℝ, 1000 * (a / 1000) = a by intro a; ring]
  apply (div_le_iff₀ (denom_pos _ _)).2
  simpa only [pow_two, mul_assoc] using hr

set_option maxHeartbeats 1000000 in
theorem score_mono (e : ℕ) {q r : ℕ} (h : q ≤ r) :
    score e q ≤ score e r := by
  have he : (0 : ℝ) ≤ (e : ℝ) := by positivity
  have hq : (q : ℝ) ≤ r := by exact_mod_cast h
  unfold score
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (div_le_div_iff₀ (denom_pos e q) (denom_pos e r)).2
  simp only [denom, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have h1 : (0 : ℝ) ≤ ((r : ℝ) - q) * e := mul_nonneg (sub_nonneg.mpr hq) he
  have h2 : (0 : ℝ) ≤ ((r : ℝ) - q) * (e : ℝ)^2 := mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg _)
  linarith [show (6720000 * (r : ℝ) - 84000 * (e : ℝ)^2) *
        (8400 + 840 * (e : ℝ) + 1600 * (q : ℝ) + (e : ℝ)*e) -
      (6720000 * (q : ℝ) - 84000 * (e : ℝ)^2) *
        (8400 + 840 * (e : ℝ) + 1600 * (r : ℝ) + (e : ℝ)*e) =
      56448000000 * ((r : ℝ) - q) + 5644800000 * (((r : ℝ) - q)*e) +
        141120000 * (((r : ℝ)-q)*(e : ℝ)^2) by ring]

theorem coarse_check :
    ∀ e : Fin 57, scoreOK e.val (e.val*e.val) (806 * (e.val : ℤ)) = true := by decide +kernel

theorem high_check : ∀ e : Fin 57, 12 ≤ e.val →
    scoreOK e.val (e.val*e.val) (39999 - 806 * (56 - (e.val : ℤ))) = true := by decide +kernel

abbrev Rects := Fin 13 → Finset Ix

def selected (R C : Rects) (i j : Ix) : Finset (Fin 13) :=
  Finset.univ.filter (fun k => i ∈ R k ∧ j ∈ C k)

def mult (R C : Rects) (i j : Ix) : ℕ := (selected R C i j).card

def GoodCover (B : Ix → Ix → Bool) (R C : Rects) : Prop :=
  ∀ i j, 0 < mult R C i j ↔ B i j = true

def excess (B : Ix → Ix → Bool) (R C : Rects) (i j : Ix) : ℕ :=
  mult R C i j - bit (B i j)

def exSum (B : Ix → Ix → Bool) (R C : Rects) (i : Ix) : ℕ :=
  ∑ j, excess B R C i j

def exQuad (B : Ix → Ix → Bool) (R C : Rects) (i : Ix) : ℕ :=
  ∑ j, excess B R C i j * excess B R C i j

def area (R C : Rects) (k : Fin 13) : ℕ := (R k).card * (C k).card

theorem mult_split (B : Ix → Ix → Bool) (R C : Rects) (hc : GoodCover B R C) (i j : Ix) :
    mult R C i j = bit (B i j) + excess B R C i j := by
  have hh := (hc i j)
  unfold excess
  cases hb : B i j with
  | false => simp [bit]
  | true =>
    have hp := hh.mpr hb
    simp only [hb, bit, ite_true]
    omega

theorem excess_support (B : Ix → Ix → Bool) (R C : Rects) (hc : GoodCover B R C)
    (i j : Ix) (h : B i j = false) : excess B R C i j = 0 := by
  have hz : mult R C i j = 0 := Nat.eq_zero_of_not_pos (fun hp => by simpa [h] using (hc i j).mp hp)
  simp [excess, hz]

theorem sum_bit (B : Ix → Ix → Bool) (hB : WellSpaced B) (i : Ix) :
    (∑ j, bit (B i j)) = 20 := by
  simp [Fintype.sum_prod_type, hB.1]

theorem mult_sum (R C : Rects) (i : Ix) :
    (∑ j, mult R C i j) = ∑ k : Fin 13, if i ∈ R k then (C k).card else 0 := by
  simp only [mult, selected, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : i ∈ R k
  · simp only [h, true_and, ite_true]
    simpa using (Finset.card_filter (fun j => j ∈ C k) (Finset.univ : Finset Ix)).symm
  · simp [h]

theorem area_split (B : Ix → Ix → Bool) (R C : Rects) (hB : WellSpaced B)
    (hc : GoodCover B R C) :
    (∑ k, area R C k) = 500 + ∑ i, exSum B R C i := by
  have h (i : Ix) : (∑ j, mult R C i j) = 20 + exSum B R C i := by
    simp_rw [mult_split B R C hc i, Finset.sum_add_distrib, sum_bit B hB, exSum]
  have hh : (∑ i, ∑ j, mult R C i j) = ∑ k, area R C k := by
    simp_rw [mult_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [area]
    have he : (∑ i : Ix, if i ∈ R k then (C k).card else 0) =
        ∑ i ∈ (Finset.univ.filter (fun i : Ix => i ∈ R k)), (C k).card :=
      by rw [Finset.sum_filter]
    rw [he]
    simp [nsmul_eq_mul]

  rw [← hh]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num

set_option maxHeartbeats 1000000 in
theorem row_error_bound (B : Ix → Ix → Bool) (R C : Rects) (hB : WellSpaced B)
    (hc : GoodCover B R C) : (40 : ℝ) ≤ ∑ i, score (exSum B R C i) (exQuad B R C i) := by
  let g : Fin 13 → V := fun k => embed (fun j => if j ∈ C k then 1 else 0)
  let U := Submodule.span ℝ (Set.range g)
  let m : Ix → Ix → ℝ := fun i j => (mult R C i j : ℝ)
  let z : Ix → Ix → ℝ := fun i j => (excess B R C i j : ℝ)
  let d : Ix → ℝ := fun i => (denom (exSum B R C i) (exQuad B R C i) : ℝ) / 2000
  let a : Ix → ℝ := fun i => (21/5 + (21/100 : ℝ) * (exSum B R C i : ℝ)) / d i
  have hd : Module.finrank ℝ U ≤ 13 := by
    have := finrank_span_le_card (R := ℝ) (Set.range g)
    have hn := Fintype.card_range_le g
    rw [Set.toFinset_card] at this
    exact this.trans (by simpa using hn)
  have hm (i : Ix) : embed (m i) ∈ U := by
    have he : embed (m i) = ∑ k ∈ Finset.univ.filter (fun k : Fin 13 => i ∈ R k), g k := by
      rw [← map_sum]
      congr 1
      ext j
      simp only [m, mult, selected, Finset.card_filter, Finset.sum_apply, Finset.sum_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hi : i ∈ R k <;> by_cases hj : j ∈ C k <;> simp [hi, hj]
    rw [he]
    exact U.sum_mem (fun k _ => Submodule.subset_span (Set.mem_range_self k))
  refine (frame_lower B hB U hd (fun i => a i • embed (m i)) (fun i => U.smul_mem _ (hm i))).trans ?_
  apply Finset.sum_le_sum
  intro i _
  let e := exSum B R C i
  let q := exQuad B R C i
  have hms : m i = flag B i + z i := by
    ext j
    simp only [m, z, flag, Pi.add_apply]
    exact_mod_cast mult_split B R C hc i j
  have hzn : ∀ j, 0 ≤ z i j := fun j => by dsimp [z]; positivity
  have hze : total (z i) = (e : ℝ) := by simp only [total, z, e, exSum, Nat.cast_sum]
  have hzq : (∑ j, (z i j)^2) = (q : ℝ) := by simp only [z, q, exQuad, pow_two, Nat.cast_sum, Nat.cast_mul]
  have hdpos : 0 < d i := div_pos (denom_pos _ _) (by norm_num)
  have hv : ‖embed (flag B i)‖ ^ 2 = 21/5 := by
    rw [← real_inner_self_eq_norm_sq, gram B hB]
    norm_num
  have hip : inner ℝ (embed (flag B i)) (embed (z i)) = (21/100 : ℝ) * e := by
    rw [inner_embed, flag_total B hB]
    have hterm (j : Ix) : flag B i j * z i j = z i j := by
      cases hb : B i j with
      | true => simp [flag, hb, bit]
      | false => simp only [flag, hb, bit, Bool.false_eq_true, ite_false, Nat.cast_zero, zero_mul, z, excess_support B R C hc i j hb]
    simp_rw [hterm, flag_blocks B hB, ← Finset.mul_sum, ← total_blocks, hze]
    rw [show (∑ j, z i j) = (e : ℝ) from hze]
    ring
  have hn : ‖embed (m i)‖ ^ 2 ≤ d i := by
    rw [hms, map_add, norm_add_sq_real, hv, hip]
    have hz := embed_sq_le (z i) hzn
    rw [hze, hzq] at hz
    dsimp only [d]
    change _ ≤ (denom e q : ℝ) / 2000
    simp only [denom, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith
  have hib : inner ℝ (embed (flag B i)) (embed (m i)) = 21/5 + (21/100 : ℝ)*e := by
    rw [hms, map_add, inner_add_right, real_inner_self_eq_norm_sq, hv, hip]
  change ‖embed (flag B i) - a i • embed (m i)‖ ^ 2 ≤ score e q
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, hv, hib]
  calc
    _ ≤ 21/5 - 2 * (a i * (21/5 + (21/100 : ℝ)*e)) + (a i)^2 * d i := by
      gcongr
    _ = _ := by
      change _ = score e q
      have ha : a i = (21/5 + (21/100 : ℝ)*e) / ((denom e q : ℝ)/2000) := rfl
      rw [ha]
      unfold score
      change _ = _
      have hnz : (denom e q : ℝ) ≠ 0 := ne_of_gt (denom_pos _ _)
      change _ = _
      dsimp only [d]
      change 21/5 - 2 * ((21/5 + (21/100 : ℝ)*e) / ((denom e q : ℝ)/2000) *
        (21/5 + (21/100 : ℝ)*e)) + ((21/5 + (21/100 : ℝ)*e) / ((denom e q : ℝ)/2000))^2 *
        ((denom e q : ℝ)/2000) = _
      field_simp [hnz]
      simp only [denom, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring

theorem exQuad_le (B : Ix → Ix → Bool) (R C : Rects) (i : Ix) :
    exQuad B R C i ≤ exSum B R C i * exSum B R C i := by
  have h := sum_sq_nonneg_terms (fun j => (excess B R C i j : ℝ)) (fun _ => by positivity)
  simp only [pow_two] at h
  unfold exQuad exSum
  exact_mod_cast h

set_option maxHeartbeats 1000000 in
theorem high_control (B : Ix → Ix → Bool) (R C : Rects) (hB : WellSpaced B)
    (hc : GoodCover B R C) (hw : (∑ i, exSum B R C i) ≤ 56) :
    50 ≤ (∑ i, exSum B R C i) ∧ ∀ i, exSum B R C i ≤ 11 := by
  let e := exSum B R C
  let q := exQuad B R C
  have he54 (i : Ix) : e i ≤ 56 :=
    (Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hw
  have hr := row_error_bound B R C hB hc
  change 40 ≤ ∑ i, score (e i) (q i) at hr
  have hmono (i : Ix) : score (e i) (q i) ≤ score (e i) (e i * e i) :=
    score_mono _ (exQuad_le _ _ _ _)
  have hcoarse (i : Ix) : 1000 * score (e i) (q i) ≤ 806 * (e i : ℝ) := by
    have hs := scoreOK_sound (coarse_check ⟨e i, by have := he54 i; omega⟩)
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hs
    exact (mul_le_mul_of_nonneg_left (hmono i) (by norm_num)).trans hs
  constructor
  · by_contra! hh
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hcoarse i)
    simp only [← Finset.mul_sum, ← Nat.cast_sum] at h
    have hh' : ((∑ i, e i : ℕ) : ℝ) ≤ 49 := by
      exact_mod_cast (show (∑ i, e i) ≤ 49 by dsimp [e] at *; omega)
    linarith
  · intro i
    by_contra! hi
    have hi9 : 12 ≤ e i := by dsimp [e]; omega
    have hs := scoreOK_sound (high_check ⟨e i, by have := he54 i; omega⟩ hi9)
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hs
    have hh : ∀ j : Ix, 1000 * score (e j) (q j) ≤ 806 * (e j : ℝ) -
        (if j = i then 5137 else 0) := by
      intro j
      by_cases hj : j = i
      · subst j
        simp only [ite_true]
        have hm := (mul_le_mul_of_nonneg_left (hmono i) (show (0:ℝ) ≤ 1000 by norm_num)).trans hs
        linarith
      · rw [ite_eq_right hj, sub_zero]
        exact hcoarse j
    have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hh j)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)] at h
    have hw' : ((∑ i, e i : ℕ) : ℝ) ≤ 56 := by exact_mod_cast hw
    linarith

def shapes : List (ℕ × ℕ) := [(4, 11), (11, 4), (6, 7), (7, 6), (4, 10), (5, 8), (8, 5), (10, 4), (3, 13), (13, 3), (3, 12), (4, 9), (6, 6), (9, 4), (12, 3)]

def coeffs : List ℤ := [-12324, 2465, 6964, 3698, 4354, 2465, 3419, 4930, 6839, 2153, 8008, 2391, 3163, 4786, 5691, 7396, -12323, 6964, 2465, 4354, 3698, 6839, 4930, 3419, 2465, 8008, 2153, 7773, 5885, 3698, 2996, 2153, 52010, 2961, 1]

def chargeCode (code : ℕ) : ℤ :=
  if code < 269488128 then
    if code < 3145744 then
      if code < 73984 then
        if code < 8208 then
          if code < 784 then
            if code < 288 then
              if code < 34 then
                if code < 33 then
                  if code == 18 then (-564) else 0
                else
                  if code == 33 then (-110) else 0
              else
                if code < 258 then
                  if code == 34 then (1206) else 0
                else
                  if code < 273 then
                    if code == 258 then (-378) else 0
                  else
                    if code == 273 then (410) else 0
            else
              if code < 528 then
                if code < 513 then
                  if code == 288 then (298) else 0
                else
                  if code == 513 then (-378) else 0
              else
                if code < 529 then
                  if code == 528 then (298) else 0
                else
                  if code < 768 then
                    if code == 529 then (-954) else 0
                  else
                    if code == 768 then (-378) else 0
          else
            if code < 4368 then
              if code < 4098 then
                if code < 1024 then
                  if code == 784 then (928) else 0
                else
                  if code == 1024 then (94) else 0
              else
                if code < 4113 then
                  if code == 4098 then (-699) else 0
                else
                  if code < 4128 then
                    if code == 4113 then (-154) else 0
                  else
                    if code == 4128 then (378) else 0
            else
              if code < 4624 then
                if code < 4608 then
                  if code == 4368 then (278) else 0
                else
                  if code < 4609 then
                    if code == 4608 then (-175) else 0
                  else
                    if code == 4609 then (-1241) else 0
              else
                if code < 4864 then
                  if code == 4624 then (-174) else 0
                else
                  if code < 8193 then
                    if code == 4864 then (745) else 0
                  else
                    if code == 8193 then (-298) else 0
        else
          if code < 65569 then
            if code < 8704 then
              if code < 8448 then
                if code < 8209 then
                  if code == 8208 then (378) else 0
                else
                  if code == 8209 then (-868) else 0
              else
                if code < 8449 then
                  if code == 8448 then (206) else 0
                else
                  if code < 8464 then
                    if code == 8449 then (174) else 0
                  else
                    if code == 8464 then (469) else 0
            else
              if code < 12544 then
                if code < 12288 then
                  if code == 8704 then (-494) else 0
                else
                  if code < 12289 then
                    if code == 12288 then (378) else 0
                  else
                    if code == 12289 then (272) else 0
              else
                if code < 16384 then
                  if code == 12544 then (-745) else 0
                else
                  if code < 65568 then
                    if code == 16384 then (-94) else 0
                  else
                    if code == 65568 then (564) else 0
          else
            if code < 69648 then
              if code < 66048 then
                if code < 65793 then
                  if code == 65569 then (-1153) else 0
                else
                  if code == 65793 then (-378) else 0
              else
                if code < 66304 then
                  if code == 66048 then (-378) else 0
                else
                  if code < 69633 then
                    if code == 66304 then (454) else 0
                  else
                    if code == 69633 then (-298) else 0
            else
              if code < 70144 then
                if code < 69649 then
                  if code == 69648 then (-504) else 0
                else
                  if code < 69904 then
                    if code == 69649 then (566) else 0
                  else
                    if code == 69904 then (-1134) else 0
              else
                if code < 73728 then
                  if code == 70144 then (-469) else 0
                else
                  if code < 73744 then
                    if code == 73728 then (-298) else 0
                  else
                    if code == 73744 then (-792) else 0
      else
        if code < 1053184 then
          if code < 1048578 then
            if code < 131328 then
              if code < 131073 then
                if code < 77824 then
                  if code == 73984 then (174) else 0
                else
                  if code == 77824 then (272) else 0
              else
                if code < 131088 then
                  if code == 131073 then (-378) else 0
                else
                  if code < 131104 then
                    if code == 131088 then (-842) else 0
                  else
                    if code == 131104 then (-1306) else 0
            else
              if code < 135168 then
                if code < 131344 then
                  if code == 131328 then (-378) else 0
                else
                  if code == 131344 then (715) else 0
              else
                if code < 135184 then
                  if code == 135168 then (-298) else 0
                else
                  if code < 196608 then
                    if code == 135184 then (-1494) else 0
                  else
                    if code == 196608 then (-378) else 0
          else
            if code < 1049088 then
              if code < 1048609 then
                if code < 1048608 then
                  if code == 1048578 then (264) else 0
                else
                  if code == 1048608 then (883) else 0
              else
                if code < 1048848 then
                  if code == 1048609 then (-868) else 0
                else
                  if code < 1048849 then
                    if code == 1048848 then (34) else 0
                  else
                    if code == 1048849 then (715) else 0
            else
              if code < 1052688 then
                if code < 1049104 then
                  if code == 1049088 then (298) else 0
                else
                  if code < 1049344 then
                    if code == 1049104 then (-494) else 0
                  else
                    if code == 1049344 then (-906) else 0
              else
                if code < 1052689 then
                  if code == 1052688 then (378) else 0
                else
                  if code < 1052944 then
                    if code == 1052689 then (-928) else 0
                  else
                    if code == 1052944 then (-570) else 0
        else
          if code < 1118464 then
            if code < 1060864 then
              if code < 1056769 then
                if code < 1056768 then
                  if code == 1053184 then (472) else 0
                else
                  if code == 1056768 then (206) else 0
              else
                if code < 1056784 then
                  if code == 1056769 then (-92) else 0
                else
                  if code < 1057024 then
                    if code == 1056784 then (-94) else 0
                  else
                    if code == 1057024 then (742) else 0
            else
              if code < 1114144 then
                if code < 1114113 then
                  if code == 1060864 then (-454) else 0
                else
                  if code < 1114128 then
                    if code == 1114113 then (298) else 0
                  else
                    if code == 1114128 then (-298) else 0
              else
                if code < 1114384 then
                  if code == 1114144 then (1220) else 0
                else
                  if code < 1118224 then
                    if code == 1114384 then (-1105) else 0
                  else
                    if code == 1118224 then (-1137) else 0
          else
            if code < 2097424 then
              if code < 2097153 then
                if code < 1122304 then
                  if code == 1118464 then (643) else 0
                else
                  if code == 1122304 then (-92) else 0
              else
                if code < 2097168 then
                  if code == 2097153 then (238) else 0
                else
                  if code < 2097169 then
                    if code == 2097168 then (238) else 0
                  else
                    if code == 2097169 then (1153) else 0
            else
              if code < 2101264 then
                if code < 2097664 then
                  if code == 2097424 then (-796) else 0
                else
                  if code < 2101248 then
                    if code == 2097664 then (792) else 0
                  else
                    if code == 2101248 then (378) else 0
              else
                if code < 2101504 then
                  if code == 2101264 then (-454) else 0
                else
                  if code < 2162704 then
                    if code == 2101504 then (-880) else 0
                  else
                    if code == 2162704 then (-1309) else 0
    else
      if code < 33554433 then
        if code < 16843008 then
          if code < 16777729 then
            if code < 16777234 then
              if code < 3149824 then
                if code < 3145984 then
                  if code == 3145744 then (-1051) else 0
                else
                  if code == 3145984 then (1204) else 0
              else
                if code < 16777218 then
                  if code == 3149824 then (981) else 0
                else
                  if code < 16777233 then
                    if code == 16777218 then (-378) else 0
                  else
                    if code == 16777233 then (298) else 0
            else
              if code < 16777473 then
                if code < 16777248 then
                  if code == 16777234 then (868) else 0
                else
                  if code == 16777248 then (791) else 0
              else
                if code < 16777489 then
                  if code == 16777473 then (-378) else 0
                else
                  if code < 16777728 then
                    if code == 16777489 then (928) else 0
                  else
                    if code == 16777728 then (166) else 0
          else
            if code < 16781569 then
              if code < 16777984 then
                if code < 16777744 then
                  if code == 16777729 then (94) else 0
                else
                  if code == 16777744 then (92) else 0
              else
                if code < 16781313 then
                  if code == 16777984 then (454) else 0
                else
                  if code < 16781329 then
                    if code == 16781313 then (-34) else 0
                  else
                    if code == 16781329 then (-715) else 0
            else
              if code < 16789504 then
                if code < 16785408 then
                  if code == 16781569 then (570) else 0
                else
                  if code < 16785409 then
                    if code == 16785408 then (-298) else 0
                  else
                    if code == 16785409 then (494) else 0
              else
                if code < 16842753 then
                  if code == 16789504 then (171) else 0
                else
                  if code < 16842769 then
                    if code == 16842753 then (-378) else 0
                  else
                    if code == 16842769 then (868) else 0
        else
          if code < 17826049 then
            if code < 16847104 then
              if code < 16843264 then
                if code < 16843024 then
                  if code == 16843008 then (-378) else 0
                else
                  if code == 16843024 then (-981) else 0
              else
                if code < 16846848 then
                  if code == 16843264 then (94) else 0
                else
                  if code < 16846864 then
                    if code == 16846848 then (154) else 0
                  else
                    if code == 16846864 then (-1040) else 0
            else
              if code < 16908304 then
                if code < 16850944 then
                  if code == 16847104 then (417) else 0
                else
                  if code < 16908288 then
                    if code == 16850944 then (494) else 0
                  else
                    if code == 16908288 then (-378) else 0
              else
                if code < 16912384 then
                  if code == 16908304 then (-1430) else 0
                else
                  if code < 17825793 then
                    if code == 16912384 then (-469) else 0
                  else
                    if code == 17825793 then (298) else 0
          else
            if code < 17833984 then
              if code < 17826304 then
                if code < 17826064 then
                  if code == 17826049 then (-171) else 0
                else
                  if code == 17826064 then (-472) else 0
              else
                if code < 17829889 then
                  if code == 17826304 then (570) else 0
                else
                  if code < 17829904 then
                    if code == 17829889 then (472) else 0
                  else
                    if code == 17829904 then (171) else 0
            else
              if code < 17895424 then
                if code < 17891344 then
                  if code == 17833984 then (-570) else 0
                else
                  if code < 17891584 then
                    if code == 17891344 then (-1283) else 0
                  else
                    if code == 17891584 then (-171) else 0
              else
                if code < 18874384 then
                  if code == 17895424 then (-1204) else 0
                else
                  if code < 18878464 then
                    if code == 18874384 then (-869) else 0
                  else
                    if code == 18878464 then (869) else 0
      else
        if code < 268435969 then
          if code < 33620224 then
            if code < 33558529 then
              if code < 33554449 then
                if code < 33554448 then
                  if code == 33554433 then (166) else 0
                else
                  if code == 33554448 then (-238) else 0
              else
                if code < 33554688 then
                  if code == 33554449 then (-1153) else 0
                else
                  if code < 33554689 then
                    if code == 33554688 then (-378) else 0
                  else
                    if code == 33554689 then (454) else 0
            else
              if code < 33562624 then
                if code < 33558784 then
                  if code == 33558529 then (796) else 0
                else
                  if code == 33558784 then (880) else 0
              else
                if code < 33619968 then
                  if code == 33562624 then (-792) else 0
                else
                  if code < 33619969 then
                    if code == 33619968 then (166) else 0
                  else
                    if code == 33619969 then (94) else 0
          else
            if code < 268435458 then
              if code < 50331648 then
                if code < 34603009 then
                  if code == 33620224 then (454) else 0
                else
                  if code == 34603009 then (570) else 0
              else
                if code < 50331649 then
                  if code == 50331648 then (166) else 0
                else
                  if code < 50335744 then
                    if code == 50331649 then (968) else 0
                  else
                    if code == 50335744 then (-1204) else 0
            else
              if code < 268435728 then
                if code < 268435474 then
                  if code == 268435458 then (-564) else 0
                else
                  if code < 268435713 then
                    if code == 268435474 then (1153) else 0
                  else
                    if code == 268435713 then (504) else 0
              else
                if code < 268435729 then
                  if code == 268435728 then (298) else 0
                else
                  if code < 268435968 then
                    if code == 268435729 then (-566) else 0
                  else
                    if code == 268435968 then (298) else 0
        else
          if code < 268501248 then
            if code < 268443648 then
              if code < 268439568 then
                if code < 268436224 then
                  if code == 268435969 then (-954) else 0
                else
                  if code == 268436224 then (-272) else 0
              else
                if code < 268439809 then
                  if code == 268439568 then (378) else 0
                else
                  if code < 268440064 then
                    if code == 268439809 then (1134) else 0
                  else
                    if code == 268440064 then (-174) else 0
            else
              if code < 268500993 then
                if code < 268443904 then
                  if code == 268443648 then (378) else 0
                else
                  if code < 268447744 then
                    if code == 268443904 then (469) else 0
                  else
                    if code == 268447744 then (-454) else 0
              else
                if code < 268501008 then
                  if code == 268500993 then (298) else 0
                else
                  if code < 268501009 then
                    if code == 268501008 then (-298) else 0
                  else
                    if code == 268501009 then (1153) else 0
          else
            if code < 269484033 then
              if code < 268501504 then
                if code < 268501264 then
                  if code == 268501248 then (-298) else 0
                else
                  if code == 268501264 then (-948) else 0
              else
                if code < 268505089 then
                  if code == 268501504 then (792) else 0
                else
                  if code < 268570624 then
                    if code == 268505089 then (948) else 0
                  else
                    if code == 268570624 then (1105) else 0
            else
              if code < 269484288 then
                if code < 269484048 then
                  if code == 269484033 then (504) else 0
                else
                  if code < 269484049 then
                    if code == 269484048 then (378) else 0
                  else
                    if code == 269484049 then (-868) else 0
              else
                if code < 269484289 then
                  if code == 269484288 then (504) else 0
                else
                  if code < 269484544 then
                    if code == 269484289 then (1040) else 0
                  else
                    if code == 269484544 then (-494) else 0
  else
    if code < 68736253954 then
      if code < 4296015888 then
        if code < 536871168 then
          if code < 285212688 then
            if code < 269549824 then
              if code < 269488384 then
                if code < 269488129 then
                  if code == 269488128 then (378) else 0
                else
                  if code == 269488129 then (981) else 0
              else
                if code < 269492224 then
                  if code == 269488384 then (-570) else 0
                else
                  if code < 269549584 then
                    if code == 269492224 then (-94) else 0
                  else
                    if code == 269549584 then (-792) else 0
            else
              if code < 270532624 then
                if code < 270532609 then
                  if code == 269549824 then (1040) else 0
                else
                  if code == 270532609 then (1446) else 0
              else
                if code < 285212673 then
                  if code == 270532624 then (-94) else 0
                else
                  if code < 285212674 then
                    if code == 285212673 then (298) else 0
                  else
                    if code == 285212674 then (792) else 0
          else
            if code < 285278209 then
              if code < 285213184 then
                if code < 285212929 then
                  if code == 285212688 then (-298) else 0
                else
                  if code == 285212929 then (1137) else 0
              else
                if code < 285216769 then
                  if code == 285213184 then (92) else 0
                else
                  if code < 285217024 then
                    if code == 285216769 then (1105) else 0
                  else
                    if code == 285217024 then (-643) else 0
            else
              if code < 286265344 then
                if code < 285282304 then
                  if code == 285278209 then (792) else 0
                else
                  if code < 286261249 then
                    if code == 285282304 then (-1204) else 0
                  else
                    if code == 286261249 then (1283) else 0
              else
                if code < 536870914 then
                  if code == 286265344 then (171) else 0
                else
                  if code < 536870928 then
                    if code == 536870914 then (1727) else 0
                  else
                    if code == 536870928 then (378) else 0
        else
          if code < 4294967584 then
            if code < 537919744 then
              if code < 536875009 then
                if code < 536875008 then
                  if code == 536871168 then (298) else 0
                else
                  if code == 536875008 then (378) else 0
              else
                if code < 536936704 then
                  if code == 536875009 then (-715) else 0
                else
                  if code < 537919488 then
                    if code == 536936704 then (-948) else 0
                  else
                    if code == 537919488 then (378) else 0
            else
              if code < 4294967328 then
                if code < 805306368 then
                  if code == 537919744 then (469) else 0
                else
                  if code < 4294967313 then
                    if code == 805306368 then (378) else 0
                  else
                    if code == 4294967313 then (110) else 0
              else
                if code < 4294967553 then
                  if code == 4294967328 then (-316) else 0
                else
                  if code < 4294967568 then
                    if code == 4294967553 then (230) else 0
                  else
                    if code == 4294967568 then (410) else 0
          else
            if code < 4294971648 then
              if code < 4294967824 then
                if code < 4294967808 then
                  if code == 4294967584 then (-911) else 0
                else
                  if code == 4294967808 then (-34) else 0
              else
                if code < 4294971393 then
                  if code == 4294967824 then (698) else 0
                else
                  if code < 4294971408 then
                    if code == 4294971393 then (-34) else 0
                  else
                    if code == 4294971408 then (-110) else 0
            else
              if code < 4295032864 then
                if code < 4294975504 then
                  if code == 4294971648 then (-34) else 0
                else
                  if code < 4294979584 then
                    if code == 4294975504 then (-865) else 0
                  else
                    if code == 4294979584 then (517) else 0
              else
                if code < 4295033088 then
                  if code == 4295032864 then (-1398) else 0
                else
                  if code < 4295036928 then
                    if code == 4295033088 then (338) else 0
                  else
                    if code == 4295036928 then (-34) else 0
      else
        if code < 68719477504 then
          if code < 4563402753 then
            if code < 4311744528 then
              if code < 4296016128 then
                if code < 4296015904 then
                  if code == 4296015888 then (-459) else 0
                else
                  if code == 4296015904 then (-865) else 0
              else
                if code < 4296019984 then
                  if code == 4296016128 then (264) else 0
                else
                  if code < 4311744513 then
                    if code == 4296019984 then (887) else 0
                  else
                    if code == 4311744513 then (-34) else 0
            else
              if code < 4311748624 then
                if code < 4311748608 then
                  if code == 4311744528 then (44) else 0
                else
                  if code == 4311748608 then (-34) else 0
              else
                if code < 4311748864 then
                  if code == 4311748624 then (1042) else 0
                else
                  if code < 4311752704 then
                    if code == 4311748864 then (438) else 0
                  else
                    if code == 4311752704 then (914) else 0
          else
            if code < 4563407104 then
              if code < 4563403008 then
                if code < 4563402768 then
                  if code == 4563402753 then (676) else 0
                else
                  if code == 4563402768 then (-459) else 0
              else
                if code < 4563403264 then
                  if code == 4563403008 then (-184) else 0
                else
                  if code < 4563406848 then
                    if code == 4563403264 then (1193) else 0
                  else
                    if code == 4563406848 then (-110) else 0
            else
              if code < 68719476993 then
                if code < 68719476738 then
                  if code == 4563407104 then (964) else 0
                else
                  if code < 68719476753 then
                    if code == 68719476738 then (316) else 0
                  else
                    if code == 68719476753 then (652) else 0
              else
                if code < 68719477008 then
                  if code == 68719476993 then (110) else 0
                else
                  if code < 68719477249 then
                    if code == 68719477008 then (34) else 0
                  else
                    if code == 68719477249 then (865) else 0
        else
          if code < 68719546369 then
            if code < 68719484928 then
              if code < 68719480834 then
                if code < 68719480833 then
                  if code == 68719477504 then (-517) else 0
                else
                  if code == 68719480833 then (-410) else 0
              else
                if code < 68719480848 then
                  if code == 68719480834 then (-1271) else 0
                else
                  if code < 68719481088 then
                    if code == 68719480848 then (-230) else 0
                  else
                    if code == 68719481088 then (34) else 0
            else
              if code < 68719542288 then
                if code < 68719484929 then
                  if code == 68719484928 then (34) else 0
                else
                  if code < 68719542273 then
                    if code == 68719484929 then (-698) else 0
                  else
                    if code == 68719542273 then (459) else 0
              else
                if code < 68719542529 then
                  if code == 68719542288 then (-676) else 0
                else
                  if code < 68719546368 then
                    if code == 68719542529 then (741) else 0
                  else
                    if code == 68719546368 then (184) else 0
          else
            if code < 68720525568 then
              if code < 68719550464 then
                if code < 68719546624 then
                  if code == 68719546369 then (840) else 0
                else
                  if code == 68719546624 then (-964) else 0
              else
                if code < 68720525313 then
                  if code == 68719550464 then (-1193) else 0
                else
                  if code < 68720525328 then
                    if code == 68720525313 then (-44) else 0
                  else
                    if code == 68720525328 then (34) else 0
            else
              if code < 68720529409 then
                if code < 68720525569 then
                  if code == 68720525568 then (34) else 0
                else
                  if code < 68720525824 then
                    if code == 68720525569 then (1164) else 0
                  else
                    if code == 68720525824 then (-914) else 0
              else
                if code < 68720529664 then
                  if code == 68720529409 then (991) else 0
                else
                  if code < 68736253953 then
                    if code == 68720529664 then (-438) else 0
                  else
                    if code == 68736253953 then (459) else 0
    else
      if code < 281474976711184 then
        if code < 1099511636224 then
          if code < 73014448384 then
            if code < 68987916288 then
              if code < 68736258048 then
                if code < 68736254209 then
                  if code == 68736253954 then (865) else 0
                else
                  if code == 68736254209 then (-887) else 0
              else
                if code < 68987912194 then
                  if code == 68736258048 then (-264) else 0
                else
                  if code < 68987912448 then
                    if code == 68987912194 then (1398) else 0
                  else
                    if code == 68987912448 then (34) else 0
            else
              if code < 73014444048 then
                if code < 73014444033 then
                  if code == 68987916288 then (-338) else 0
                else
                  if code == 73014444033 then (316) else 0
              else
                if code < 73014444288 then
                  if code == 73014444048 then (-316) else 0
                else
                  if code < 73014448128 then
                    if code == 73014444288 then (-78) else 0
                  else
                    if code == 73014448128 then (78) else 0
          else
            if code < 1099511628048 then
              if code < 1099511627808 then
                if code < 1099511627793 then
                  if code == 73014448384 then (-979) else 0
                else
                  if code == 1099511627793 then (348) else 0
              else
                if code < 1099511627809 then
                  if code == 1099511627808 then (916) else 0
                else
                  if code < 1099511628033 then
                    if code == 1099511627809 then (1004) else 0
                  else
                    if code == 1099511628033 then (457) else 0
            else
              if code < 1099511631873 then
                if code < 1099511628064 then
                  if code == 1099511628048 then (-531) else 0
                else
                  if code < 1099511628304 then
                    if code == 1099511628064 then (1277) else 0
                  else
                    if code == 1099511628304 then (817) else 0
              else
                if code < 1099511632144 then
                  if code == 1099511631873 then (204) else 0
                else
                  if code < 1099511635984 then
                    if code == 1099511632144 then (1159) else 0
                  else
                    if code == 1099511635984 then (-1240) else 0
        else
          if code < 17592186049024 then
            if code < 17592186044688 then
              if code < 17592186044448 then
                if code < 17592186044418 then
                  if code == 1099511636224 then (112) else 0
                else
                  if code == 17592186044418 then (320) else 0
              else
                if code < 17592186044449 then
                  if code == 17592186044448 then (-355) else 0
                else
                  if code < 17592186044673 then
                    if code == 17592186044449 then (-1135) else 0
                  else
                    if code == 17592186044673 then (320) else 0
            else
              if code < 17592186045184 then
                if code < 17592186044689 then
                  if code == 17592186044688 then (-355) else 0
                else
                  if code < 17592186044944 then
                    if code == 17592186044689 then (1003) else 0
                  else
                    if code == 17592186044944 then (-985) else 0
              else
                if code < 17592186048529 then
                  if code == 17592186045184 then (803) else 0
                else
                  if code < 17592186048784 then
                    if code == 17592186048529 then (915) else 0
                  else
                    if code == 17592186048784 then (-643) else 0
          else
            if code < 281474976710688 then
              if code < 17592186056704 then
                if code < 17592186052624 then
                  if code == 17592186049024 then (229) else 0
                else
                  if code == 17592186052624 then (1187) else 0
              else
                if code < 281474976710658 then
                  if code == 17592186056704 then (970) else 0
                else
                  if code < 281474976710673 then
                    if code == 281474976710658 then (710) else 0
                  else
                    if code == 281474976710673 then (-154) else 0
            else
              if code < 281474976710929 then
                if code < 281474976710913 then
                  if code == 281474976710688 then (971) else 0
                else
                  if code < 281474976710928 then
                    if code == 281474976710913 then (-154) else 0
                  else
                    if code == 281474976710928 then (-154) else 0
              else
                if code < 281474976711168 then
                  if code == 281474976710929 then (-1087) else 0
                else
                  if code < 281474976711169 then
                    if code == 281474976711168 then (-206) else 0
                  else
                    if code == 281474976711169 then (998) else 0
      else
        if code < 4503599627374608 then
          if code < 281474976722944 then
            if code < 281474976715264 then
              if code < 281474976714769 then
                if code < 281474976714768 then
                  if code == 281474976711184 then (-174) else 0
                else
                  if code == 281474976714768 then (378) else 0
              else
                if code < 281474976715009 then
                  if code == 281474976714769 then (-868) else 0
                else
                  if code < 281474976715024 then
                    if code == 281474976715009 then (618) else 0
                  else
                    if code == 281474976715024 then (469) else 0
            else
              if code < 281474976718849 then
                if code < 281474976718848 then
                  if code == 281474976715264 then (1242) else 0
                else
                  if code == 281474976718848 then (378) else 0
              else
                if code < 281474976718864 then
                  if code == 281474976718849 then (-928) else 0
                else
                  if code < 281474976719104 then
                    if code == 281474976718864 then (-454) else 0
                  else
                    if code == 281474976719104 then (-570) else 0
          else
            if code < 4503599627370753 then
              if code < 4503599627370513 then
                if code < 4503599627370498 then
                  if code == 281474976722944 then (-94) else 0
                else
                  if code == 4503599627370498 then (258) else 0
              else
                if code < 4503599627370514 then
                  if code == 4503599627370513 then (331) else 0
                else
                  if code < 4503599627370528 then
                    if code == 4503599627370514 then (1051) else 0
                  else
                    if code == 4503599627370528 then (949) else 0
            else
              if code < 4503599627371008 then
                if code < 4503599627370768 then
                  if code == 4503599627370753 then (258) else 0
                else
                  if code < 4503599627370769 then
                    if code == 4503599627370768 then (-233) else 0
                  else
                    if code == 4503599627370769 then (1193) else 0
              else
                if code < 4503599627371009 then
                  if code == 4503599627371008 then (258) else 0
                else
                  if code < 4503599627374593 then
                    if code == 4503599627371009 then (417) else 0
                  else
                    if code == 4503599627374593 then (258) else 0
        else
          if code < 72057594037928208 then
            if code < 4503599627378944 then
              if code < 4503599627374848 then
                if code < 4503599627374609 then
                  if code == 4503599627374608 then (-154) else 0
                else
                  if code == 4503599627374609 then (-1093) else 0
              else
                if code < 4503599627374849 then
                  if code == 4503599627374848 then (-193) else 0
                else
                  if code < 4503599627378689 then
                    if code == 4503599627374849 then (546) else 0
                  else
                    if code == 4503599627378689 then (888) else 0
            else
              if code < 72057594037927953 then
                if code < 4503599627382784 then
                  if code == 4503599627378944 then (-62) else 0
                else
                  if code < 72057594037927938 then
                    if code == 4503599627382784 then (-720) else 0
                  else
                    if code == 72057594037927938 then (-63) else 0
              else
                if code < 72057594037927954 then
                  if code == 72057594037927953 then (-63) else 0
                else
                  if code < 72057594037928193 then
                    if code == 72057594037927954 then (1362) else 0
                  else
                    if code == 72057594037928193 then (-575) else 0
          else
            if code < 72057594037932048 then
              if code < 72057594037928704 then
                if code < 72057594037928449 then
                  if code == 72057594037928208 then (34) else 0
                else
                  if code == 72057594037928449 then (1051) else 0
              else
                if code < 72057594037932033 then
                  if code == 72057594037928704 then (-517) else 0
                else
                  if code < 72057594037932034 then
                    if code == 72057594037932033 then (154) else 0
                  else
                    if code == 72057594037932034 then (796) else 0
            else
              if code < 72057594037932544 then
                if code < 72057594037932288 then
                  if code == 72057594037932048 then (-338) else 0
                else
                  if code < 72057594037932289 then
                    if code == 72057594037932288 then (34) else 0
                  else
                    if code == 72057594037932289 then (-1040) else 0
              else
                if code < 72057594037936128 then
                  if code == 72057594037932544 then (126) else 0
                else
                  if code < 72057594037936129 then
                    if code == 72057594037936128 then (34) else 0
                  else
                    if code == 72057594037936129 then (-698) else 0

def width (side : Bool) (k : ℕ) : ℕ :=
  let ab := shapes.getD k (0,0)
  if side then ab.2 else ab.1

def isAnchor (k : ℕ) : ℕ := if k < 2 then 1 else 0
def costs : List ℕ := [0, 0, 0, 0, 2, 2, 2, 2, 3, 3, 6, 6, 6, 6, 6]
def cost (k : ℕ) : ℕ := costs.getD k 0

def tally (f : ℕ → ℕ) (xs : List ℕ) : ℕ := (xs.map f).sum
def widths (side : Bool) : List ℕ → ℕ := tally (width side)

def base (side : Bool) : ℤ := coeffs.getD (if side then 16 else 0) 0
def payment (side : Bool) (k : ℕ) : ℤ := coeffs.getD ((if side then 17 else 1) + k) 0
def slotBudget : ℤ := coeffs.getD 32 0
def anchorBudget : ℤ := coeffs.getD 33 0
def costBudget : ℤ := coeffs.getD 34 0

def charge (xs : List ℕ) : ℤ :=
  let code := (xs.map (fun k => (16 : ℕ)^k)).sum
  chargeCode code

def signedCharge (side : Bool) (xs : List ℕ) : ℤ :=
  if side then charge xs else -charge xs

def minCharge (side : Bool) (p : List ℕ) (r : ℕ) : ℤ :=
  if r ≤ 1 then 0 else
    ((p.sublists.filter (fun q => decide (q.length = r+1 ∧ widths (!side) q ≤ 31))).map
      (signedCharge side)).foldr min 100000

def enumProfile (side : Bool) : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | n + 1, lo, cap =>
      [] :: (List.range' lo (15-lo)).flatMap (fun k =>
        if width side k ≤ cap then (enumProfile side n k (cap-width side k)).map (List.cons k)
        else [])

def parts : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, e, _ => if e = 0 then [[]] else []
  | n+1, e, lo => if e = 0 then [[]] else
      (List.range' lo (e+1-lo)).flatMap (fun k => (parts n (e-k) k).map (List.cons k))

def profileOK (side : Bool) (p : List ℕ) : Bool :=
  let s := widths side p
  if 20 ≤ s ∧ tally isAnchor p ≤ 5 ∧ tally cost p ≤ 6 then
    let e := s-20
    (parts e e 1).all (fun qs =>
      scoreOK e (tally (fun r => r*r) qs)
        (base side + (p.map (payment side)).sum + (qs.map (minCharge side p)).sum))
  else true

def checkFrom (side : Bool) (pre : List ℕ) (m lo cap : ℕ) : Bool :=
  ((enumProfile side m lo cap).map (fun t => pre ++ t)).all (profileOK side)

theorem checkFrom_split (side : Bool) (pre : List ℕ) (m lo cap : ℕ)
    (h0 : profileOK side pre = true)
    (h : ∀ k, lo ≤ k → k < 15 → width side k ≤ cap →
      checkFrom side (pre ++ [k]) m k (cap - width side k) = true) :
    checkFrom side pre (m+1) lo cap = true := by
  unfold checkFrom
  rw [enumProfile]
  simp only [List.map_cons, List.append_nil, List.all_cons, h0, Bool.true_and]
  rw [List.all_eq_true]
  intro x hx
  simp only [List.mem_map, List.mem_flatMap, List.mem_range'_1] at hx
  obtain ⟨t, ⟨k, ⟨hk1, hk2⟩, ht⟩, rfl⟩ := hx
  by_cases hw : width side k ≤ cap
  · rw [if_pos hw] at ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    have := List.all_eq_true.mp (h k hk1 (by omega) hw) (pre ++ [k] ++ u)
      (List.mem_map.mpr ⟨u, hu, rfl⟩)
    simpa using this
  · rw [if_neg hw] at ht
    simp at ht


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk7 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) 7 0 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk8 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [1]) 7 1 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk9 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) 7 2 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk10 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) 7 3 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk11 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) 7 4 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk12 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) 7 5 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk13 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [6]) 7 6 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk14 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [7]) 7 7 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk15 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [8]) 7 8 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk16 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [10]) 7 10 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk17 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [11]) 7 11 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk18 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [12]) 7 12 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk19 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [13]) 7 13 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk6 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) 8 0 (((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) 7 0 (((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk7
      · exact chk8
      · exact chk9
      · exact chk10
      · exact chk11
      · exact chk12
      · exact chk13
      · exact chk14
      · exact chk15
      · exact absurd h3 (by decide)
      · exact chk16
      · exact chk17
      · exact chk18
      · exact chk19
      · exact absurd h3 (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk20 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [1]) 8 1 (((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk22 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [2]) 7 2 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk23 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [3]) 7 3 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk24 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) 7 4 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk25 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [5]) 7 5 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk26 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [6]) 7 6 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk27 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [8]) 7 8 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk28 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [10]) 7 10 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk29 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [11]) 7 11 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk30 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [12]) 7 12 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk31 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [13]) 7 13 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk21 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) 8 2 (((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) 7 2 (((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk22
      · exact chk23
      · exact chk24
      · exact chk25
      · exact chk26
      · exact absurd h3 (by decide)
      · exact chk27
      · exact absurd h3 (by decide)
      · exact chk28
      · exact chk29
      · exact chk30
      · exact chk31
      · exact absurd h3 (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk33 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [3]) 7 3 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk34 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [4]) 7 4 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk35 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [5]) 7 5 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk36 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [6]) 7 6 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk37 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [8]) 7 8 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk38 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [10]) 7 10 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk39 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [11]) 7 11 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk40 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [12]) 7 12 ((((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk32 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) 8 3 (((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) 7 3 (((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk33
      · exact chk34
      · exact chk35
      · exact chk36
      · exact absurd h3 (by decide)
      · exact chk37
      · exact absurd h3 (by decide)
      · exact chk38
      · exact chk39
      · exact chk40
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk41 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) 8 4 (((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk42 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) 8 5 (((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk43 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [6]) 8 6 (((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk44 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [7]) 8 7 (((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk45 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [8]) 8 8 (((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk46 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [9]) 8 9 (((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk47 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [10]) 8 10 (((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk48 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [11]) 8 11 (((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk49 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [12]) 8 12 (((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk50 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [13]) 8 13 (((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk51 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [14]) 8 14 (((((31 - width false 0) - width false 0) - width false 0) - width false 0) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk5 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) 9 0 ((((31 - width false 0) - width false 0) - width false 0) - width false 0) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) 8 0 ((((31 - width false 0) - width false 0) - width false 0) - width false 0) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk6
      · exact chk20
      · exact chk21
      · exact chk32
      · exact chk41
      · exact chk42
      · exact chk43
      · exact chk44
      · exact chk45
      · exact chk46
      · exact chk47
      · exact chk48
      · exact chk49
      · exact chk50
      · exact chk51
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk52 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [1]) 9 1 ((((31 - width false 0) - width false 0) - width false 0) - width false 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk54 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [2]) 8 2 (((((31 - width false 0) - width false 0) - width false 0) - width false 2) - width false 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk55 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [3]) 8 3 (((((31 - width false 0) - width false 0) - width false 0) - width false 2) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk56 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) 8 4 (((((31 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk57 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [5]) 8 5 (((((31 - width false 0) - width false 0) - width false 0) - width false 2) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk58 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [6]) 8 6 (((((31 - width false 0) - width false 0) - width false 0) - width false 2) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk59 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [7]) 8 7 (((((31 - width false 0) - width false 0) - width false 0) - width false 2) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk60 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [8]) 8 8 (((((31 - width false 0) - width false 0) - width false 0) - width false 2) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk61 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [9]) 8 9 (((((31 - width false 0) - width false 0) - width false 0) - width false 2) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk62 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [10]) 8 10 (((((31 - width false 0) - width false 0) - width false 0) - width false 2) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk63 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [11]) 8 11 (((((31 - width false 0) - width false 0) - width false 0) - width false 2) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk64 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [12]) 8 12 (((((31 - width false 0) - width false 0) - width false 0) - width false 2) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk65 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [13]) 8 13 (((((31 - width false 0) - width false 0) - width false 0) - width false 2) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk66 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [14]) 8 14 (((((31 - width false 0) - width false 0) - width false 0) - width false 2) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk53 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) 9 2 ((((31 - width false 0) - width false 0) - width false 0) - width false 2) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) 8 2 ((((31 - width false 0) - width false 0) - width false 0) - width false 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk54
      · exact chk55
      · exact chk56
      · exact chk57
      · exact chk58
      · exact chk59
      · exact chk60
      · exact chk61
      · exact chk62
      · exact chk63
      · exact chk64
      · exact chk65
      · exact chk66
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk68 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [3]) 8 3 (((((31 - width false 0) - width false 0) - width false 0) - width false 3) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk69 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [4]) 8 4 (((((31 - width false 0) - width false 0) - width false 0) - width false 3) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk70 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [5]) 8 5 (((((31 - width false 0) - width false 0) - width false 0) - width false 3) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk71 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [6]) 8 6 (((((31 - width false 0) - width false 0) - width false 0) - width false 3) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk72 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [7]) 8 7 (((((31 - width false 0) - width false 0) - width false 0) - width false 3) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk73 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [8]) 8 8 (((((31 - width false 0) - width false 0) - width false 0) - width false 3) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk74 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [10]) 8 10 (((((31 - width false 0) - width false 0) - width false 0) - width false 3) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk75 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [11]) 8 11 (((((31 - width false 0) - width false 0) - width false 0) - width false 3) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk76 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [12]) 8 12 (((((31 - width false 0) - width false 0) - width false 0) - width false 3) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk77 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [13]) 8 13 (((((31 - width false 0) - width false 0) - width false 0) - width false 3) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk78 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [14]) 8 14 (((((31 - width false 0) - width false 0) - width false 0) - width false 3) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk67 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) 9 3 ((((31 - width false 0) - width false 0) - width false 0) - width false 3) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) 8 3 ((((31 - width false 0) - width false 0) - width false 0) - width false 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk68
      · exact chk69
      · exact chk70
      · exact chk71
      · exact chk72
      · exact chk73
      · exact absurd h3 (by decide)
      · exact chk74
      · exact chk75
      · exact chk76
      · exact chk77
      · exact chk78
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk79 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) 9 4 ((((31 - width false 0) - width false 0) - width false 0) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk80 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [5]) 9 5 ((((31 - width false 0) - width false 0) - width false 0) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk81 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [6]) 9 6 ((((31 - width false 0) - width false 0) - width false 0) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk82 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [7]) 9 7 ((((31 - width false 0) - width false 0) - width false 0) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk83 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [8]) 9 8 ((((31 - width false 0) - width false 0) - width false 0) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk84 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [9]) 9 9 ((((31 - width false 0) - width false 0) - width false 0) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk85 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [10]) 9 10 ((((31 - width false 0) - width false 0) - width false 0) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk86 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [11]) 9 11 ((((31 - width false 0) - width false 0) - width false 0) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk87 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [12]) 9 12 ((((31 - width false 0) - width false 0) - width false 0) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk88 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [13]) 9 13 ((((31 - width false 0) - width false 0) - width false 0) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk89 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [14]) 9 14 ((((31 - width false 0) - width false 0) - width false 0) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk4 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [0]) 10 0 (((31 - width false 0) - width false 0) - width false 0) = true :=
  checkFrom_split false ((([] ++ [0]) ++ [0]) ++ [0]) 9 0 (((31 - width false 0) - width false 0) - width false 0) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk5
      · exact chk52
      · exact chk53
      · exact chk67
      · exact chk79
      · exact chk80
      · exact chk81
      · exact chk82
      · exact chk83
      · exact chk84
      · exact chk85
      · exact chk86
      · exact chk87
      · exact chk88
      · exact chk89
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk91 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [1]) 9 1 ((((31 - width false 0) - width false 0) - width false 1) - width false 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk92 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [2]) 9 2 ((((31 - width false 0) - width false 0) - width false 1) - width false 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk93 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [3]) 9 3 ((((31 - width false 0) - width false 0) - width false 1) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk94 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [4]) 9 4 ((((31 - width false 0) - width false 0) - width false 1) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk95 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [5]) 9 5 ((((31 - width false 0) - width false 0) - width false 1) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk96 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [6]) 9 6 ((((31 - width false 0) - width false 0) - width false 1) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk97 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [7]) 9 7 ((((31 - width false 0) - width false 0) - width false 1) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk98 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [8]) 9 8 ((((31 - width false 0) - width false 0) - width false 1) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk99 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [10]) 9 10 ((((31 - width false 0) - width false 0) - width false 1) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk100 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [11]) 9 11 ((((31 - width false 0) - width false 0) - width false 1) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk101 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [12]) 9 12 ((((31 - width false 0) - width false 0) - width false 1) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk102 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [13]) 9 13 ((((31 - width false 0) - width false 0) - width false 1) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk103 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [14]) 9 14 ((((31 - width false 0) - width false 0) - width false 1) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk90 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [1]) 10 1 (((31 - width false 0) - width false 0) - width false 1) = true :=
  checkFrom_split false ((([] ++ [0]) ++ [0]) ++ [1]) 9 1 (((31 - width false 0) - width false 0) - width false 1) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk91
      · exact chk92
      · exact chk93
      · exact chk94
      · exact chk95
      · exact chk96
      · exact chk97
      · exact chk98
      · exact absurd h3 (by decide)
      · exact chk99
      · exact chk100
      · exact chk101
      · exact chk102
      · exact chk103
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk106 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [2]) 8 2 (((((31 - width false 0) - width false 0) - width false 2) - width false 2) - width false 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk107 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [3]) 8 3 (((((31 - width false 0) - width false 0) - width false 2) - width false 2) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk108 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [4]) 8 4 (((((31 - width false 0) - width false 0) - width false 2) - width false 2) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk109 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [5]) 8 5 (((((31 - width false 0) - width false 0) - width false 2) - width false 2) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk110 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [6]) 8 6 (((((31 - width false 0) - width false 0) - width false 2) - width false 2) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk111 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [7]) 8 7 (((((31 - width false 0) - width false 0) - width false 2) - width false 2) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk112 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [8]) 8 8 (((((31 - width false 0) - width false 0) - width false 2) - width false 2) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk113 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [10]) 8 10 (((((31 - width false 0) - width false 0) - width false 2) - width false 2) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk114 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [11]) 8 11 (((((31 - width false 0) - width false 0) - width false 2) - width false 2) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk115 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [12]) 8 12 (((((31 - width false 0) - width false 0) - width false 2) - width false 2) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk116 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [13]) 8 13 (((((31 - width false 0) - width false 0) - width false 2) - width false 2) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk105 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) 9 2 ((((31 - width false 0) - width false 0) - width false 2) - width false 2) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) 8 2 ((((31 - width false 0) - width false 0) - width false 2) - width false 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk106
      · exact chk107
      · exact chk108
      · exact chk109
      · exact chk110
      · exact chk111
      · exact chk112
      · exact absurd h3 (by decide)
      · exact chk113
      · exact chk114
      · exact chk115
      · exact chk116
      · exact absurd h3 (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk117 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) 9 3 ((((31 - width false 0) - width false 0) - width false 2) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk118 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) 9 4 ((((31 - width false 0) - width false 0) - width false 2) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk119 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [5]) 9 5 ((((31 - width false 0) - width false 0) - width false 2) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk120 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [6]) 9 6 ((((31 - width false 0) - width false 0) - width false 2) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk121 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [7]) 9 7 ((((31 - width false 0) - width false 0) - width false 2) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk122 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [8]) 9 8 ((((31 - width false 0) - width false 0) - width false 2) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk123 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [9]) 9 9 ((((31 - width false 0) - width false 0) - width false 2) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk124 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [10]) 9 10 ((((31 - width false 0) - width false 0) - width false 2) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk125 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [11]) 9 11 ((((31 - width false 0) - width false 0) - width false 2) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk126 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [12]) 9 12 ((((31 - width false 0) - width false 0) - width false 2) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk127 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [13]) 9 13 ((((31 - width false 0) - width false 0) - width false 2) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk128 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [14]) 9 14 ((((31 - width false 0) - width false 0) - width false 2) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk104 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [2]) 10 2 (((31 - width false 0) - width false 0) - width false 2) = true :=
  checkFrom_split false ((([] ++ [0]) ++ [0]) ++ [2]) 9 2 (((31 - width false 0) - width false 0) - width false 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk105
      · exact chk117
      · exact chk118
      · exact chk119
      · exact chk120
      · exact chk121
      · exact chk122
      · exact chk123
      · exact chk124
      · exact chk125
      · exact chk126
      · exact chk127
      · exact chk128
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk130 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) 9 3 ((((31 - width false 0) - width false 0) - width false 3) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk131 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [4]) 9 4 ((((31 - width false 0) - width false 0) - width false 3) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk132 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [5]) 9 5 ((((31 - width false 0) - width false 0) - width false 3) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk133 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [6]) 9 6 ((((31 - width false 0) - width false 0) - width false 3) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk134 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [7]) 9 7 ((((31 - width false 0) - width false 0) - width false 3) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk135 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [8]) 9 8 ((((31 - width false 0) - width false 0) - width false 3) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk136 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [9]) 9 9 ((((31 - width false 0) - width false 0) - width false 3) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk137 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [10]) 9 10 ((((31 - width false 0) - width false 0) - width false 3) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk138 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [11]) 9 11 ((((31 - width false 0) - width false 0) - width false 3) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk139 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [12]) 9 12 ((((31 - width false 0) - width false 0) - width false 3) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk140 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [13]) 9 13 ((((31 - width false 0) - width false 0) - width false 3) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk141 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [14]) 9 14 ((((31 - width false 0) - width false 0) - width false 3) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk129 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [3]) 10 3 (((31 - width false 0) - width false 0) - width false 3) = true :=
  checkFrom_split false ((([] ++ [0]) ++ [0]) ++ [3]) 9 3 (((31 - width false 0) - width false 0) - width false 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk130
      · exact chk131
      · exact chk132
      · exact chk133
      · exact chk134
      · exact chk135
      · exact chk136
      · exact chk137
      · exact chk138
      · exact chk139
      · exact chk140
      · exact chk141
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk142 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [4]) 10 4 (((31 - width false 0) - width false 0) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk143 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [5]) 10 5 (((31 - width false 0) - width false 0) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk144 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [6]) 10 6 (((31 - width false 0) - width false 0) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk145 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [7]) 10 7 (((31 - width false 0) - width false 0) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk146 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [8]) 10 8 (((31 - width false 0) - width false 0) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk147 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [9]) 10 9 (((31 - width false 0) - width false 0) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk148 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [10]) 10 10 (((31 - width false 0) - width false 0) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk149 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [11]) 10 11 (((31 - width false 0) - width false 0) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk150 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [12]) 10 12 (((31 - width false 0) - width false 0) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk151 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [13]) 10 13 (((31 - width false 0) - width false 0) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk152 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [14]) 10 14 (((31 - width false 0) - width false 0) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk3 : checkFrom false (([] ++ [0]) ++ [0]) 11 0 ((31 - width false 0) - width false 0) = true :=
  checkFrom_split false (([] ++ [0]) ++ [0]) 10 0 ((31 - width false 0) - width false 0) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk4
      · exact chk90
      · exact chk104
      · exact chk129
      · exact chk142
      · exact chk143
      · exact chk144
      · exact chk145
      · exact chk146
      · exact chk147
      · exact chk148
      · exact chk149
      · exact chk150
      · exact chk151
      · exact chk152
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk154 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [1]) 10 1 (((31 - width false 0) - width false 1) - width false 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk155 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [2]) 10 2 (((31 - width false 0) - width false 1) - width false 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk156 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [3]) 10 3 (((31 - width false 0) - width false 1) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk157 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [4]) 10 4 (((31 - width false 0) - width false 1) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk158 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [5]) 10 5 (((31 - width false 0) - width false 1) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk159 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [6]) 10 6 (((31 - width false 0) - width false 1) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk160 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [7]) 10 7 (((31 - width false 0) - width false 1) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk161 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [8]) 10 8 (((31 - width false 0) - width false 1) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk162 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [9]) 10 9 (((31 - width false 0) - width false 1) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk163 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [10]) 10 10 (((31 - width false 0) - width false 1) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk164 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [11]) 10 11 (((31 - width false 0) - width false 1) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk165 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [12]) 10 12 (((31 - width false 0) - width false 1) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk166 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [13]) 10 13 (((31 - width false 0) - width false 1) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk167 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [14]) 10 14 (((31 - width false 0) - width false 1) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk153 : checkFrom false (([] ++ [0]) ++ [1]) 11 1 ((31 - width false 0) - width false 1) = true :=
  checkFrom_split false (([] ++ [0]) ++ [1]) 10 1 ((31 - width false 0) - width false 1) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk154
      · exact chk155
      · exact chk156
      · exact chk157
      · exact chk158
      · exact chk159
      · exact chk160
      · exact chk161
      · exact chk162
      · exact chk163
      · exact chk164
      · exact chk165
      · exact chk166
      · exact chk167
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk170 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [2]) 9 2 ((((31 - width false 0) - width false 2) - width false 2) - width false 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk171 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [3]) 9 3 ((((31 - width false 0) - width false 2) - width false 2) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk172 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [4]) 9 4 ((((31 - width false 0) - width false 2) - width false 2) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk173 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [5]) 9 5 ((((31 - width false 0) - width false 2) - width false 2) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk174 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [6]) 9 6 ((((31 - width false 0) - width false 2) - width false 2) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk175 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [7]) 9 7 ((((31 - width false 0) - width false 2) - width false 2) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk176 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [8]) 9 8 ((((31 - width false 0) - width false 2) - width false 2) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk177 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [9]) 9 9 ((((31 - width false 0) - width false 2) - width false 2) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk178 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [10]) 9 10 ((((31 - width false 0) - width false 2) - width false 2) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk179 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [11]) 9 11 ((((31 - width false 0) - width false 2) - width false 2) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk180 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [12]) 9 12 ((((31 - width false 0) - width false 2) - width false 2) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk181 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [13]) 9 13 ((((31 - width false 0) - width false 2) - width false 2) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk182 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [14]) 9 14 ((((31 - width false 0) - width false 2) - width false 2) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk169 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [2]) 10 2 (((31 - width false 0) - width false 2) - width false 2) = true :=
  checkFrom_split false ((([] ++ [0]) ++ [2]) ++ [2]) 9 2 (((31 - width false 0) - width false 2) - width false 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk170
      · exact chk171
      · exact chk172
      · exact chk173
      · exact chk174
      · exact chk175
      · exact chk176
      · exact chk177
      · exact chk178
      · exact chk179
      · exact chk180
      · exact chk181
      · exact chk182
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk184 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [3]) 9 3 ((((31 - width false 0) - width false 2) - width false 3) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk185 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [4]) 9 4 ((((31 - width false 0) - width false 2) - width false 3) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk186 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [5]) 9 5 ((((31 - width false 0) - width false 2) - width false 3) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk187 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [6]) 9 6 ((((31 - width false 0) - width false 2) - width false 3) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk188 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [7]) 9 7 ((((31 - width false 0) - width false 2) - width false 3) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk189 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [8]) 9 8 ((((31 - width false 0) - width false 2) - width false 3) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk190 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [9]) 9 9 ((((31 - width false 0) - width false 2) - width false 3) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk191 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [10]) 9 10 ((((31 - width false 0) - width false 2) - width false 3) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk192 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [11]) 9 11 ((((31 - width false 0) - width false 2) - width false 3) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk193 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [12]) 9 12 ((((31 - width false 0) - width false 2) - width false 3) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk194 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [13]) 9 13 ((((31 - width false 0) - width false 2) - width false 3) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk195 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [14]) 9 14 ((((31 - width false 0) - width false 2) - width false 3) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk183 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [3]) 10 3 (((31 - width false 0) - width false 2) - width false 3) = true :=
  checkFrom_split false ((([] ++ [0]) ++ [2]) ++ [3]) 9 3 (((31 - width false 0) - width false 2) - width false 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk184
      · exact chk185
      · exact chk186
      · exact chk187
      · exact chk188
      · exact chk189
      · exact chk190
      · exact chk191
      · exact chk192
      · exact chk193
      · exact chk194
      · exact chk195
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk196 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [4]) 10 4 (((31 - width false 0) - width false 2) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk197 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [5]) 10 5 (((31 - width false 0) - width false 2) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk198 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [6]) 10 6 (((31 - width false 0) - width false 2) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk199 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [7]) 10 7 (((31 - width false 0) - width false 2) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk200 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [8]) 10 8 (((31 - width false 0) - width false 2) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk201 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [9]) 10 9 (((31 - width false 0) - width false 2) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk202 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [10]) 10 10 (((31 - width false 0) - width false 2) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk203 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [11]) 10 11 (((31 - width false 0) - width false 2) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk204 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [12]) 10 12 (((31 - width false 0) - width false 2) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk205 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [13]) 10 13 (((31 - width false 0) - width false 2) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk206 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [14]) 10 14 (((31 - width false 0) - width false 2) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk168 : checkFrom false (([] ++ [0]) ++ [2]) 11 2 ((31 - width false 0) - width false 2) = true :=
  checkFrom_split false (([] ++ [0]) ++ [2]) 10 2 ((31 - width false 0) - width false 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk169
      · exact chk183
      · exact chk196
      · exact chk197
      · exact chk198
      · exact chk199
      · exact chk200
      · exact chk201
      · exact chk202
      · exact chk203
      · exact chk204
      · exact chk205
      · exact chk206
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk208 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [3]) 10 3 (((31 - width false 0) - width false 3) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk209 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [4]) 10 4 (((31 - width false 0) - width false 3) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk210 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [5]) 10 5 (((31 - width false 0) - width false 3) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk211 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [6]) 10 6 (((31 - width false 0) - width false 3) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk212 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [7]) 10 7 (((31 - width false 0) - width false 3) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk213 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [8]) 10 8 (((31 - width false 0) - width false 3) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk214 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [9]) 10 9 (((31 - width false 0) - width false 3) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk215 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [10]) 10 10 (((31 - width false 0) - width false 3) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk216 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [11]) 10 11 (((31 - width false 0) - width false 3) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk217 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [12]) 10 12 (((31 - width false 0) - width false 3) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk218 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [13]) 10 13 (((31 - width false 0) - width false 3) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk219 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [14]) 10 14 (((31 - width false 0) - width false 3) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk207 : checkFrom false (([] ++ [0]) ++ [3]) 11 3 ((31 - width false 0) - width false 3) = true :=
  checkFrom_split false (([] ++ [0]) ++ [3]) 10 3 ((31 - width false 0) - width false 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk208
      · exact chk209
      · exact chk210
      · exact chk211
      · exact chk212
      · exact chk213
      · exact chk214
      · exact chk215
      · exact chk216
      · exact chk217
      · exact chk218
      · exact chk219
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk220 : checkFrom false (([] ++ [0]) ++ [4]) 11 4 ((31 - width false 0) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk221 : checkFrom false (([] ++ [0]) ++ [5]) 11 5 ((31 - width false 0) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk222 : checkFrom false (([] ++ [0]) ++ [6]) 11 6 ((31 - width false 0) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk223 : checkFrom false (([] ++ [0]) ++ [7]) 11 7 ((31 - width false 0) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk224 : checkFrom false (([] ++ [0]) ++ [8]) 11 8 ((31 - width false 0) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk225 : checkFrom false (([] ++ [0]) ++ [9]) 11 9 ((31 - width false 0) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk226 : checkFrom false (([] ++ [0]) ++ [10]) 11 10 ((31 - width false 0) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk227 : checkFrom false (([] ++ [0]) ++ [11]) 11 11 ((31 - width false 0) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk228 : checkFrom false (([] ++ [0]) ++ [12]) 11 12 ((31 - width false 0) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk229 : checkFrom false (([] ++ [0]) ++ [13]) 11 13 ((31 - width false 0) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk230 : checkFrom false (([] ++ [0]) ++ [14]) 11 14 ((31 - width false 0) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk2 : checkFrom false ([] ++ [0]) 12 0 (31 - width false 0) = true :=
  checkFrom_split false ([] ++ [0]) 11 0 (31 - width false 0) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk3
      · exact chk153
      · exact chk168
      · exact chk207
      · exact chk220
      · exact chk221
      · exact chk222
      · exact chk223
      · exact chk224
      · exact chk225
      · exact chk226
      · exact chk227
      · exact chk228
      · exact chk229
      · exact chk230
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk232 : checkFrom false (([] ++ [1]) ++ [1]) 11 1 ((31 - width false 1) - width false 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk234 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [2]) 10 2 (((31 - width false 1) - width false 2) - width false 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk235 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [3]) 10 3 (((31 - width false 1) - width false 2) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk236 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [4]) 10 4 (((31 - width false 1) - width false 2) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk237 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [5]) 10 5 (((31 - width false 1) - width false 2) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk238 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [6]) 10 6 (((31 - width false 1) - width false 2) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk239 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [7]) 10 7 (((31 - width false 1) - width false 2) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk240 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [8]) 10 8 (((31 - width false 1) - width false 2) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk241 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [9]) 10 9 (((31 - width false 1) - width false 2) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk242 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [10]) 10 10 (((31 - width false 1) - width false 2) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk243 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [11]) 10 11 (((31 - width false 1) - width false 2) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk244 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [12]) 10 12 (((31 - width false 1) - width false 2) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk245 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [13]) 10 13 (((31 - width false 1) - width false 2) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk246 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [14]) 10 14 (((31 - width false 1) - width false 2) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk233 : checkFrom false (([] ++ [1]) ++ [2]) 11 2 ((31 - width false 1) - width false 2) = true :=
  checkFrom_split false (([] ++ [1]) ++ [2]) 10 2 ((31 - width false 1) - width false 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk234
      · exact chk235
      · exact chk236
      · exact chk237
      · exact chk238
      · exact chk239
      · exact chk240
      · exact chk241
      · exact chk242
      · exact chk243
      · exact chk244
      · exact chk245
      · exact chk246
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk247 : checkFrom false (([] ++ [1]) ++ [3]) 11 3 ((31 - width false 1) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk248 : checkFrom false (([] ++ [1]) ++ [4]) 11 4 ((31 - width false 1) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk249 : checkFrom false (([] ++ [1]) ++ [5]) 11 5 ((31 - width false 1) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk250 : checkFrom false (([] ++ [1]) ++ [6]) 11 6 ((31 - width false 1) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk251 : checkFrom false (([] ++ [1]) ++ [7]) 11 7 ((31 - width false 1) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk252 : checkFrom false (([] ++ [1]) ++ [8]) 11 8 ((31 - width false 1) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk253 : checkFrom false (([] ++ [1]) ++ [9]) 11 9 ((31 - width false 1) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk254 : checkFrom false (([] ++ [1]) ++ [10]) 11 10 ((31 - width false 1) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk255 : checkFrom false (([] ++ [1]) ++ [11]) 11 11 ((31 - width false 1) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk256 : checkFrom false (([] ++ [1]) ++ [12]) 11 12 ((31 - width false 1) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk257 : checkFrom false (([] ++ [1]) ++ [13]) 11 13 ((31 - width false 1) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk258 : checkFrom false (([] ++ [1]) ++ [14]) 11 14 ((31 - width false 1) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk231 : checkFrom false ([] ++ [1]) 12 1 (31 - width false 1) = true :=
  checkFrom_split false ([] ++ [1]) 11 1 (31 - width false 1) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk232
      · exact chk233
      · exact chk247
      · exact chk248
      · exact chk249
      · exact chk250
      · exact chk251
      · exact chk252
      · exact chk253
      · exact chk254
      · exact chk255
      · exact chk256
      · exact chk257
      · exact chk258
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk262 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [2]) 9 2 ((((31 - width false 2) - width false 2) - width false 2) - width false 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk263 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [3]) 9 3 ((((31 - width false 2) - width false 2) - width false 2) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk264 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [4]) 9 4 ((((31 - width false 2) - width false 2) - width false 2) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk265 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [5]) 9 5 ((((31 - width false 2) - width false 2) - width false 2) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk266 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [6]) 9 6 ((((31 - width false 2) - width false 2) - width false 2) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk267 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [7]) 9 7 ((((31 - width false 2) - width false 2) - width false 2) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk268 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [8]) 9 8 ((((31 - width false 2) - width false 2) - width false 2) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk269 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [9]) 9 9 ((((31 - width false 2) - width false 2) - width false 2) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk270 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [10]) 9 10 ((((31 - width false 2) - width false 2) - width false 2) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk271 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [11]) 9 11 ((((31 - width false 2) - width false 2) - width false 2) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk272 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [12]) 9 12 ((((31 - width false 2) - width false 2) - width false 2) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk273 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [13]) 9 13 ((((31 - width false 2) - width false 2) - width false 2) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk274 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [14]) 9 14 ((((31 - width false 2) - width false 2) - width false 2) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk261 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [2]) 10 2 (((31 - width false 2) - width false 2) - width false 2) = true :=
  checkFrom_split false ((([] ++ [2]) ++ [2]) ++ [2]) 9 2 (((31 - width false 2) - width false 2) - width false 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk262
      · exact chk263
      · exact chk264
      · exact chk265
      · exact chk266
      · exact chk267
      · exact chk268
      · exact chk269
      · exact chk270
      · exact chk271
      · exact chk272
      · exact chk273
      · exact chk274
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk275 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [3]) 10 3 (((31 - width false 2) - width false 2) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk276 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [4]) 10 4 (((31 - width false 2) - width false 2) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk277 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [5]) 10 5 (((31 - width false 2) - width false 2) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk278 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [6]) 10 6 (((31 - width false 2) - width false 2) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk279 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [7]) 10 7 (((31 - width false 2) - width false 2) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk280 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [8]) 10 8 (((31 - width false 2) - width false 2) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk281 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [9]) 10 9 (((31 - width false 2) - width false 2) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk282 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [10]) 10 10 (((31 - width false 2) - width false 2) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk283 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [11]) 10 11 (((31 - width false 2) - width false 2) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk284 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [12]) 10 12 (((31 - width false 2) - width false 2) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk285 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [13]) 10 13 (((31 - width false 2) - width false 2) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk286 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [14]) 10 14 (((31 - width false 2) - width false 2) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk260 : checkFrom false (([] ++ [2]) ++ [2]) 11 2 ((31 - width false 2) - width false 2) = true :=
  checkFrom_split false (([] ++ [2]) ++ [2]) 10 2 ((31 - width false 2) - width false 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk261
      · exact chk275
      · exact chk276
      · exact chk277
      · exact chk278
      · exact chk279
      · exact chk280
      · exact chk281
      · exact chk282
      · exact chk283
      · exact chk284
      · exact chk285
      · exact chk286
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk288 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [3]) 10 3 (((31 - width false 2) - width false 3) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk289 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [4]) 10 4 (((31 - width false 2) - width false 3) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk290 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [5]) 10 5 (((31 - width false 2) - width false 3) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk291 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [6]) 10 6 (((31 - width false 2) - width false 3) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk292 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [7]) 10 7 (((31 - width false 2) - width false 3) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk293 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [8]) 10 8 (((31 - width false 2) - width false 3) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk294 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [9]) 10 9 (((31 - width false 2) - width false 3) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk295 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [10]) 10 10 (((31 - width false 2) - width false 3) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk296 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [11]) 10 11 (((31 - width false 2) - width false 3) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk297 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [12]) 10 12 (((31 - width false 2) - width false 3) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk298 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [13]) 10 13 (((31 - width false 2) - width false 3) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk299 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [14]) 10 14 (((31 - width false 2) - width false 3) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk287 : checkFrom false (([] ++ [2]) ++ [3]) 11 3 ((31 - width false 2) - width false 3) = true :=
  checkFrom_split false (([] ++ [2]) ++ [3]) 10 3 ((31 - width false 2) - width false 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk288
      · exact chk289
      · exact chk290
      · exact chk291
      · exact chk292
      · exact chk293
      · exact chk294
      · exact chk295
      · exact chk296
      · exact chk297
      · exact chk298
      · exact chk299
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk300 : checkFrom false (([] ++ [2]) ++ [4]) 11 4 ((31 - width false 2) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk301 : checkFrom false (([] ++ [2]) ++ [5]) 11 5 ((31 - width false 2) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk302 : checkFrom false (([] ++ [2]) ++ [6]) 11 6 ((31 - width false 2) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk303 : checkFrom false (([] ++ [2]) ++ [7]) 11 7 ((31 - width false 2) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk304 : checkFrom false (([] ++ [2]) ++ [8]) 11 8 ((31 - width false 2) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk305 : checkFrom false (([] ++ [2]) ++ [9]) 11 9 ((31 - width false 2) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk306 : checkFrom false (([] ++ [2]) ++ [10]) 11 10 ((31 - width false 2) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk307 : checkFrom false (([] ++ [2]) ++ [11]) 11 11 ((31 - width false 2) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk308 : checkFrom false (([] ++ [2]) ++ [12]) 11 12 ((31 - width false 2) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk309 : checkFrom false (([] ++ [2]) ++ [13]) 11 13 ((31 - width false 2) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk310 : checkFrom false (([] ++ [2]) ++ [14]) 11 14 ((31 - width false 2) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk259 : checkFrom false ([] ++ [2]) 12 2 (31 - width false 2) = true :=
  checkFrom_split false ([] ++ [2]) 11 2 (31 - width false 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk260
      · exact chk287
      · exact chk300
      · exact chk301
      · exact chk302
      · exact chk303
      · exact chk304
      · exact chk305
      · exact chk306
      · exact chk307
      · exact chk308
      · exact chk309
      · exact chk310
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk312 : checkFrom false (([] ++ [3]) ++ [3]) 11 3 ((31 - width false 3) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk313 : checkFrom false (([] ++ [3]) ++ [4]) 11 4 ((31 - width false 3) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk314 : checkFrom false (([] ++ [3]) ++ [5]) 11 5 ((31 - width false 3) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk315 : checkFrom false (([] ++ [3]) ++ [6]) 11 6 ((31 - width false 3) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk316 : checkFrom false (([] ++ [3]) ++ [7]) 11 7 ((31 - width false 3) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk317 : checkFrom false (([] ++ [3]) ++ [8]) 11 8 ((31 - width false 3) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk318 : checkFrom false (([] ++ [3]) ++ [9]) 11 9 ((31 - width false 3) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk319 : checkFrom false (([] ++ [3]) ++ [10]) 11 10 ((31 - width false 3) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk320 : checkFrom false (([] ++ [3]) ++ [11]) 11 11 ((31 - width false 3) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk321 : checkFrom false (([] ++ [3]) ++ [12]) 11 12 ((31 - width false 3) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk322 : checkFrom false (([] ++ [3]) ++ [13]) 11 13 ((31 - width false 3) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk323 : checkFrom false (([] ++ [3]) ++ [14]) 11 14 ((31 - width false 3) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk311 : checkFrom false ([] ++ [3]) 12 3 (31 - width false 3) = true :=
  checkFrom_split false ([] ++ [3]) 11 3 (31 - width false 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk312
      · exact chk313
      · exact chk314
      · exact chk315
      · exact chk316
      · exact chk317
      · exact chk318
      · exact chk319
      · exact chk320
      · exact chk321
      · exact chk322
      · exact chk323
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk324 : checkFrom false ([] ++ [4]) 12 4 (31 - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk325 : checkFrom false ([] ++ [5]) 12 5 (31 - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk326 : checkFrom false ([] ++ [6]) 12 6 (31 - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk327 : checkFrom false ([] ++ [7]) 12 7 (31 - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk328 : checkFrom false ([] ++ [8]) 12 8 (31 - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk329 : checkFrom false ([] ++ [9]) 12 9 (31 - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk330 : checkFrom false ([] ++ [10]) 12 10 (31 - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk331 : checkFrom false ([] ++ [11]) 12 11 (31 - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk332 : checkFrom false ([] ++ [12]) 12 12 (31 - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk333 : checkFrom false ([] ++ [13]) 12 13 (31 - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk334 : checkFrom false ([] ++ [14]) 12 14 (31 - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1 : checkFrom false [] 13 0 31 = true :=
  checkFrom_split false [] 12 0 31 (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk2
      · exact chk231
      · exact chk259
      · exact chk311
      · exact chk324
      · exact chk325
      · exact chk326
      · exact chk327
      · exact chk328
      · exact chk329
      · exact chk330
      · exact chk331
      · exact chk332
      · exact chk333
      · exact chk334
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk337 : checkFrom true (([] ++ [0]) ++ [0]) 11 0 ((31 - width true 0) - width true 0) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk340 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [1]) 9 1 ((((31 - width true 0) - width true 1) - width true 1) - width true 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk341 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [2]) 9 2 ((((31 - width true 0) - width true 1) - width true 1) - width true 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk342 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [3]) 9 3 ((((31 - width true 0) - width true 1) - width true 1) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk343 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [4]) 9 4 ((((31 - width true 0) - width true 1) - width true 1) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk344 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [5]) 9 5 ((((31 - width true 0) - width true 1) - width true 1) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk345 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [6]) 9 6 ((((31 - width true 0) - width true 1) - width true 1) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk346 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [7]) 9 7 ((((31 - width true 0) - width true 1) - width true 1) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk347 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [9]) 9 9 ((((31 - width true 0) - width true 1) - width true 1) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk348 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [10]) 9 10 ((((31 - width true 0) - width true 1) - width true 1) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk349 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [11]) 9 11 ((((31 - width true 0) - width true 1) - width true 1) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk350 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [12]) 9 12 ((((31 - width true 0) - width true 1) - width true 1) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk351 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [13]) 9 13 ((((31 - width true 0) - width true 1) - width true 1) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk352 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [14]) 9 14 ((((31 - width true 0) - width true 1) - width true 1) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk339 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [1]) 10 1 (((31 - width true 0) - width true 1) - width true 1) = true :=
  checkFrom_split true ((([] ++ [0]) ++ [1]) ++ [1]) 9 1 (((31 - width true 0) - width true 1) - width true 1) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk340
      · exact chk341
      · exact chk342
      · exact chk343
      · exact chk344
      · exact chk345
      · exact chk346
      · exact absurd h3 (by decide)
      · exact chk347
      · exact chk348
      · exact chk349
      · exact chk350
      · exact chk351
      · exact chk352
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk353 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [2]) 10 2 (((31 - width true 0) - width true 1) - width true 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk354 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [3]) 10 3 (((31 - width true 0) - width true 1) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk355 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [4]) 10 4 (((31 - width true 0) - width true 1) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk356 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [5]) 10 5 (((31 - width true 0) - width true 1) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk357 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [6]) 10 6 (((31 - width true 0) - width true 1) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk358 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [7]) 10 7 (((31 - width true 0) - width true 1) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk359 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [8]) 10 8 (((31 - width true 0) - width true 1) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk360 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [9]) 10 9 (((31 - width true 0) - width true 1) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk361 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [10]) 10 10 (((31 - width true 0) - width true 1) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk362 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [11]) 10 11 (((31 - width true 0) - width true 1) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk363 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [12]) 10 12 (((31 - width true 0) - width true 1) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk364 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [13]) 10 13 (((31 - width true 0) - width true 1) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk365 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [14]) 10 14 (((31 - width true 0) - width true 1) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk338 : checkFrom true (([] ++ [0]) ++ [1]) 11 1 ((31 - width true 0) - width true 1) = true :=
  checkFrom_split true (([] ++ [0]) ++ [1]) 10 1 ((31 - width true 0) - width true 1) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk339
      · exact chk353
      · exact chk354
      · exact chk355
      · exact chk356
      · exact chk357
      · exact chk358
      · exact chk359
      · exact chk360
      · exact chk361
      · exact chk362
      · exact chk363
      · exact chk364
      · exact chk365
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk366 : checkFrom true (([] ++ [0]) ++ [2]) 11 2 ((31 - width true 0) - width true 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk367 : checkFrom true (([] ++ [0]) ++ [3]) 11 3 ((31 - width true 0) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk368 : checkFrom true (([] ++ [0]) ++ [4]) 11 4 ((31 - width true 0) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk369 : checkFrom true (([] ++ [0]) ++ [5]) 11 5 ((31 - width true 0) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk370 : checkFrom true (([] ++ [0]) ++ [6]) 11 6 ((31 - width true 0) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk371 : checkFrom true (([] ++ [0]) ++ [7]) 11 7 ((31 - width true 0) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk372 : checkFrom true (([] ++ [0]) ++ [8]) 11 8 ((31 - width true 0) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk373 : checkFrom true (([] ++ [0]) ++ [9]) 11 9 ((31 - width true 0) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk374 : checkFrom true (([] ++ [0]) ++ [10]) 11 10 ((31 - width true 0) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk375 : checkFrom true (([] ++ [0]) ++ [11]) 11 11 ((31 - width true 0) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk376 : checkFrom true (([] ++ [0]) ++ [12]) 11 12 ((31 - width true 0) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk377 : checkFrom true (([] ++ [0]) ++ [13]) 11 13 ((31 - width true 0) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk378 : checkFrom true (([] ++ [0]) ++ [14]) 11 14 ((31 - width true 0) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk336 : checkFrom true ([] ++ [0]) 12 0 (31 - width true 0) = true :=
  checkFrom_split true ([] ++ [0]) 11 0 (31 - width true 0) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk337
      · exact chk338
      · exact chk366
      · exact chk367
      · exact chk368
      · exact chk369
      · exact chk370
      · exact chk371
      · exact chk372
      · exact chk373
      · exact chk374
      · exact chk375
      · exact chk376
      · exact chk377
      · exact chk378
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk384 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) 7 1 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk385 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) 7 2 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk386 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) 7 3 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk387 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [4]) 7 4 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk388 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [5]) 7 5 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk389 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) 7 6 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk390 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [7]) 7 7 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk391 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [9]) 7 9 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk392 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [11]) 7 11 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk393 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [12]) 7 12 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk394 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [13]) 7 13 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk395 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [14]) 7 14 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk383 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) 8 1 (((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) = true :=
  checkFrom_split true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) 7 1 (((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk384
      · exact chk385
      · exact chk386
      · exact chk387
      · exact chk388
      · exact chk389
      · exact chk390
      · exact absurd h3 (by decide)
      · exact chk391
      · exact absurd h3 (by decide)
      · exact chk392
      · exact chk393
      · exact chk394
      · exact chk395
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk397 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) 7 2 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk398 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [3]) 7 3 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk399 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [5]) 7 5 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk400 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [6]) 7 6 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk401 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [7]) 7 7 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk402 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [9]) 7 9 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk403 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [12]) 7 12 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk404 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [13]) 7 13 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk405 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [14]) 7 14 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk396 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) 8 2 (((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) = true :=
  checkFrom_split true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) 7 2 (((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk397
      · exact chk398
      · exact absurd h3 (by decide)
      · exact chk399
      · exact chk400
      · exact chk401
      · exact absurd h3 (by decide)
      · exact chk402
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact chk403
      · exact chk404
      · exact chk405
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk407 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [3]) 7 3 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk408 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [5]) 7 5 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk409 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [6]) 7 6 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk410 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [7]) 7 7 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk411 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [9]) 7 9 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk412 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [11]) 7 11 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk413 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [12]) 7 12 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk414 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [13]) 7 13 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk415 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [14]) 7 14 ((((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk406 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) 8 3 (((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) = true :=
  checkFrom_split true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) 7 3 (((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk407
      · exact absurd h3 (by decide)
      · exact chk408
      · exact chk409
      · exact chk410
      · exact absurd h3 (by decide)
      · exact chk411
      · exact absurd h3 (by decide)
      · exact chk412
      · exact chk413
      · exact chk414
      · exact chk415
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk416 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [4]) 8 4 (((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk417 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [5]) 8 5 (((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk418 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) 8 6 (((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk419 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [7]) 8 7 (((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk420 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [8]) 8 8 (((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk421 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [9]) 8 9 (((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk422 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [10]) 8 10 (((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk423 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [11]) 8 11 (((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk424 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [12]) 8 12 (((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk425 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [13]) 8 13 (((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk426 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [14]) 8 14 (((((31 - width true 1) - width true 1) - width true 1) - width true 1) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk382 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) 9 1 ((((31 - width true 1) - width true 1) - width true 1) - width true 1) = true :=
  checkFrom_split true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) 8 1 ((((31 - width true 1) - width true 1) - width true 1) - width true 1) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk383
      · exact chk396
      · exact chk406
      · exact chk416
      · exact chk417
      · exact chk418
      · exact chk419
      · exact chk420
      · exact chk421
      · exact chk422
      · exact chk423
      · exact chk424
      · exact chk425
      · exact chk426
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk428 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) 8 2 (((((31 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk429 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [3]) 8 3 (((((31 - width true 1) - width true 1) - width true 1) - width true 2) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk430 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [4]) 8 4 (((((31 - width true 1) - width true 1) - width true 1) - width true 2) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk431 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [5]) 8 5 (((((31 - width true 1) - width true 1) - width true 1) - width true 2) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk432 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [6]) 8 6 (((((31 - width true 1) - width true 1) - width true 1) - width true 2) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk433 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [7]) 8 7 (((((31 - width true 1) - width true 1) - width true 1) - width true 2) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk434 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [9]) 8 9 (((((31 - width true 1) - width true 1) - width true 1) - width true 2) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk435 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [10]) 8 10 (((((31 - width true 1) - width true 1) - width true 1) - width true 2) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk436 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [11]) 8 11 (((((31 - width true 1) - width true 1) - width true 1) - width true 2) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk437 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [12]) 8 12 (((((31 - width true 1) - width true 1) - width true 1) - width true 2) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk438 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [13]) 8 13 (((((31 - width true 1) - width true 1) - width true 1) - width true 2) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk439 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [14]) 8 14 (((((31 - width true 1) - width true 1) - width true 1) - width true 2) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk427 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) 9 2 ((((31 - width true 1) - width true 1) - width true 1) - width true 2) = true :=
  checkFrom_split true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) 8 2 ((((31 - width true 1) - width true 1) - width true 1) - width true 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk428
      · exact chk429
      · exact chk430
      · exact chk431
      · exact chk432
      · exact chk433
      · exact absurd h3 (by decide)
      · exact chk434
      · exact chk435
      · exact chk436
      · exact chk437
      · exact chk438
      · exact chk439
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk441 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [3]) 8 3 (((((31 - width true 1) - width true 1) - width true 1) - width true 3) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk442 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [4]) 8 4 (((((31 - width true 1) - width true 1) - width true 1) - width true 3) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk443 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [5]) 8 5 (((((31 - width true 1) - width true 1) - width true 1) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk444 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [6]) 8 6 (((((31 - width true 1) - width true 1) - width true 1) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk445 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [7]) 8 7 (((((31 - width true 1) - width true 1) - width true 1) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk446 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [8]) 8 8 (((((31 - width true 1) - width true 1) - width true 1) - width true 3) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk447 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [9]) 8 9 (((((31 - width true 1) - width true 1) - width true 1) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk448 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [10]) 8 10 (((((31 - width true 1) - width true 1) - width true 1) - width true 3) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk449 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [11]) 8 11 (((((31 - width true 1) - width true 1) - width true 1) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk450 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [12]) 8 12 (((((31 - width true 1) - width true 1) - width true 1) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk451 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [13]) 8 13 (((((31 - width true 1) - width true 1) - width true 1) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk452 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [14]) 8 14 (((((31 - width true 1) - width true 1) - width true 1) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk440 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) 9 3 ((((31 - width true 1) - width true 1) - width true 1) - width true 3) = true :=
  checkFrom_split true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) 8 3 ((((31 - width true 1) - width true 1) - width true 1) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk441
      · exact chk442
      · exact chk443
      · exact chk444
      · exact chk445
      · exact chk446
      · exact chk447
      · exact chk448
      · exact chk449
      · exact chk450
      · exact chk451
      · exact chk452
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk453 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [4]) 9 4 ((((31 - width true 1) - width true 1) - width true 1) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk454 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [5]) 9 5 ((((31 - width true 1) - width true 1) - width true 1) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk455 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [6]) 9 6 ((((31 - width true 1) - width true 1) - width true 1) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk456 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [7]) 9 7 ((((31 - width true 1) - width true 1) - width true 1) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk457 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [8]) 9 8 ((((31 - width true 1) - width true 1) - width true 1) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk458 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [9]) 9 9 ((((31 - width true 1) - width true 1) - width true 1) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk459 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [10]) 9 10 ((((31 - width true 1) - width true 1) - width true 1) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk460 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [11]) 9 11 ((((31 - width true 1) - width true 1) - width true 1) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk461 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [12]) 9 12 ((((31 - width true 1) - width true 1) - width true 1) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk462 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [13]) 9 13 ((((31 - width true 1) - width true 1) - width true 1) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk463 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [14]) 9 14 ((((31 - width true 1) - width true 1) - width true 1) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk381 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [1]) 10 1 (((31 - width true 1) - width true 1) - width true 1) = true :=
  checkFrom_split true ((([] ++ [1]) ++ [1]) ++ [1]) 9 1 (((31 - width true 1) - width true 1) - width true 1) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk382
      · exact chk427
      · exact chk440
      · exact chk453
      · exact chk454
      · exact chk455
      · exact chk456
      · exact chk457
      · exact chk458
      · exact chk459
      · exact chk460
      · exact chk461
      · exact chk462
      · exact chk463
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk465 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) 9 2 ((((31 - width true 1) - width true 1) - width true 2) - width true 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk466 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) 9 3 ((((31 - width true 1) - width true 1) - width true 2) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk467 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [4]) 9 4 ((((31 - width true 1) - width true 1) - width true 2) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk468 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [5]) 9 5 ((((31 - width true 1) - width true 1) - width true 2) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk469 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [6]) 9 6 ((((31 - width true 1) - width true 1) - width true 2) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk470 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [7]) 9 7 ((((31 - width true 1) - width true 1) - width true 2) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk471 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [8]) 9 8 ((((31 - width true 1) - width true 1) - width true 2) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk472 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [9]) 9 9 ((((31 - width true 1) - width true 1) - width true 2) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk473 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [10]) 9 10 ((((31 - width true 1) - width true 1) - width true 2) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk474 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [11]) 9 11 ((((31 - width true 1) - width true 1) - width true 2) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk475 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [12]) 9 12 ((((31 - width true 1) - width true 1) - width true 2) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk476 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [13]) 9 13 ((((31 - width true 1) - width true 1) - width true 2) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk477 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [14]) 9 14 ((((31 - width true 1) - width true 1) - width true 2) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk464 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [2]) 10 2 (((31 - width true 1) - width true 1) - width true 2) = true :=
  checkFrom_split true ((([] ++ [1]) ++ [1]) ++ [2]) 9 2 (((31 - width true 1) - width true 1) - width true 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk465
      · exact chk466
      · exact chk467
      · exact chk468
      · exact chk469
      · exact chk470
      · exact chk471
      · exact chk472
      · exact chk473
      · exact chk474
      · exact chk475
      · exact chk476
      · exact chk477
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk480 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [3]) 8 3 (((((31 - width true 1) - width true 1) - width true 3) - width true 3) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk481 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [4]) 8 4 (((((31 - width true 1) - width true 1) - width true 3) - width true 3) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk482 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [5]) 8 5 (((((31 - width true 1) - width true 1) - width true 3) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk483 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [6]) 8 6 (((((31 - width true 1) - width true 1) - width true 3) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk484 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [7]) 8 7 (((((31 - width true 1) - width true 1) - width true 3) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk485 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [9]) 8 9 (((((31 - width true 1) - width true 1) - width true 3) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk486 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [11]) 8 11 (((((31 - width true 1) - width true 1) - width true 3) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk487 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [12]) 8 12 (((((31 - width true 1) - width true 1) - width true 3) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk488 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [13]) 8 13 (((((31 - width true 1) - width true 1) - width true 3) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk489 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [14]) 8 14 (((((31 - width true 1) - width true 1) - width true 3) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk479 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) 9 3 ((((31 - width true 1) - width true 1) - width true 3) - width true 3) = true :=
  checkFrom_split true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) 8 3 ((((31 - width true 1) - width true 1) - width true 3) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk480
      · exact chk481
      · exact chk482
      · exact chk483
      · exact chk484
      · exact absurd h3 (by decide)
      · exact chk485
      · exact absurd h3 (by decide)
      · exact chk486
      · exact chk487
      · exact chk488
      · exact chk489
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk490 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [4]) 9 4 ((((31 - width true 1) - width true 1) - width true 3) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk491 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [5]) 9 5 ((((31 - width true 1) - width true 1) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk492 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [6]) 9 6 ((((31 - width true 1) - width true 1) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk493 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [7]) 9 7 ((((31 - width true 1) - width true 1) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk494 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [8]) 9 8 ((((31 - width true 1) - width true 1) - width true 3) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk495 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [9]) 9 9 ((((31 - width true 1) - width true 1) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk496 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [10]) 9 10 ((((31 - width true 1) - width true 1) - width true 3) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk497 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [11]) 9 11 ((((31 - width true 1) - width true 1) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk498 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [12]) 9 12 ((((31 - width true 1) - width true 1) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk499 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [13]) 9 13 ((((31 - width true 1) - width true 1) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk500 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [14]) 9 14 ((((31 - width true 1) - width true 1) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk478 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [3]) 10 3 (((31 - width true 1) - width true 1) - width true 3) = true :=
  checkFrom_split true ((([] ++ [1]) ++ [1]) ++ [3]) 9 3 (((31 - width true 1) - width true 1) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk479
      · exact chk490
      · exact chk491
      · exact chk492
      · exact chk493
      · exact chk494
      · exact chk495
      · exact chk496
      · exact chk497
      · exact chk498
      · exact chk499
      · exact chk500
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk501 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [4]) 10 4 (((31 - width true 1) - width true 1) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk502 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [5]) 10 5 (((31 - width true 1) - width true 1) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk503 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [6]) 10 6 (((31 - width true 1) - width true 1) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk504 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [7]) 10 7 (((31 - width true 1) - width true 1) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk505 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [8]) 10 8 (((31 - width true 1) - width true 1) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk506 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [9]) 10 9 (((31 - width true 1) - width true 1) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk507 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [10]) 10 10 (((31 - width true 1) - width true 1) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk508 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [11]) 10 11 (((31 - width true 1) - width true 1) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk509 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [12]) 10 12 (((31 - width true 1) - width true 1) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk510 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [13]) 10 13 (((31 - width true 1) - width true 1) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk511 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [14]) 10 14 (((31 - width true 1) - width true 1) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk380 : checkFrom true (([] ++ [1]) ++ [1]) 11 1 ((31 - width true 1) - width true 1) = true :=
  checkFrom_split true (([] ++ [1]) ++ [1]) 10 1 ((31 - width true 1) - width true 1) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk381
      · exact chk464
      · exact chk478
      · exact chk501
      · exact chk502
      · exact chk503
      · exact chk504
      · exact chk505
      · exact chk506
      · exact chk507
      · exact chk508
      · exact chk509
      · exact chk510
      · exact chk511
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk514 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) 9 2 ((((31 - width true 1) - width true 2) - width true 2) - width true 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk515 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [3]) 9 3 ((((31 - width true 1) - width true 2) - width true 2) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk516 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [4]) 9 4 ((((31 - width true 1) - width true 2) - width true 2) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk517 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [5]) 9 5 ((((31 - width true 1) - width true 2) - width true 2) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk518 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [6]) 9 6 ((((31 - width true 1) - width true 2) - width true 2) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk519 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [7]) 9 7 ((((31 - width true 1) - width true 2) - width true 2) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk520 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [8]) 9 8 ((((31 - width true 1) - width true 2) - width true 2) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk521 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [9]) 9 9 ((((31 - width true 1) - width true 2) - width true 2) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk522 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [10]) 9 10 ((((31 - width true 1) - width true 2) - width true 2) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk523 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [11]) 9 11 ((((31 - width true 1) - width true 2) - width true 2) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk524 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [12]) 9 12 ((((31 - width true 1) - width true 2) - width true 2) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk525 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [13]) 9 13 ((((31 - width true 1) - width true 2) - width true 2) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk526 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [14]) 9 14 ((((31 - width true 1) - width true 2) - width true 2) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk513 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [2]) 10 2 (((31 - width true 1) - width true 2) - width true 2) = true :=
  checkFrom_split true ((([] ++ [1]) ++ [2]) ++ [2]) 9 2 (((31 - width true 1) - width true 2) - width true 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk514
      · exact chk515
      · exact chk516
      · exact chk517
      · exact chk518
      · exact chk519
      · exact chk520
      · exact chk521
      · exact chk522
      · exact chk523
      · exact chk524
      · exact chk525
      · exact chk526
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk528 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) 9 3 ((((31 - width true 1) - width true 2) - width true 3) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk529 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [4]) 9 4 ((((31 - width true 1) - width true 2) - width true 3) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk530 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [5]) 9 5 ((((31 - width true 1) - width true 2) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk531 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [6]) 9 6 ((((31 - width true 1) - width true 2) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk532 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [7]) 9 7 ((((31 - width true 1) - width true 2) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk533 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [8]) 9 8 ((((31 - width true 1) - width true 2) - width true 3) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk534 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [9]) 9 9 ((((31 - width true 1) - width true 2) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk535 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [10]) 9 10 ((((31 - width true 1) - width true 2) - width true 3) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk536 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [11]) 9 11 ((((31 - width true 1) - width true 2) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk537 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [12]) 9 12 ((((31 - width true 1) - width true 2) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk538 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [13]) 9 13 ((((31 - width true 1) - width true 2) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk539 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [14]) 9 14 ((((31 - width true 1) - width true 2) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk527 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [3]) 10 3 (((31 - width true 1) - width true 2) - width true 3) = true :=
  checkFrom_split true ((([] ++ [1]) ++ [2]) ++ [3]) 9 3 (((31 - width true 1) - width true 2) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk528
      · exact chk529
      · exact chk530
      · exact chk531
      · exact chk532
      · exact chk533
      · exact chk534
      · exact chk535
      · exact chk536
      · exact chk537
      · exact chk538
      · exact chk539
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk540 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [4]) 10 4 (((31 - width true 1) - width true 2) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk541 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [5]) 10 5 (((31 - width true 1) - width true 2) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk542 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [6]) 10 6 (((31 - width true 1) - width true 2) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk543 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [7]) 10 7 (((31 - width true 1) - width true 2) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk544 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [8]) 10 8 (((31 - width true 1) - width true 2) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk545 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [9]) 10 9 (((31 - width true 1) - width true 2) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk546 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [10]) 10 10 (((31 - width true 1) - width true 2) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk547 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [11]) 10 11 (((31 - width true 1) - width true 2) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk548 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [12]) 10 12 (((31 - width true 1) - width true 2) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk549 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [13]) 10 13 (((31 - width true 1) - width true 2) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk550 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [14]) 10 14 (((31 - width true 1) - width true 2) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk512 : checkFrom true (([] ++ [1]) ++ [2]) 11 2 ((31 - width true 1) - width true 2) = true :=
  checkFrom_split true (([] ++ [1]) ++ [2]) 10 2 ((31 - width true 1) - width true 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk513
      · exact chk527
      · exact chk540
      · exact chk541
      · exact chk542
      · exact chk543
      · exact chk544
      · exact chk545
      · exact chk546
      · exact chk547
      · exact chk548
      · exact chk549
      · exact chk550
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk553 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [3]) 9 3 ((((31 - width true 1) - width true 3) - width true 3) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk554 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [4]) 9 4 ((((31 - width true 1) - width true 3) - width true 3) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk555 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [5]) 9 5 ((((31 - width true 1) - width true 3) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk556 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [6]) 9 6 ((((31 - width true 1) - width true 3) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk557 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [7]) 9 7 ((((31 - width true 1) - width true 3) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk558 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [8]) 9 8 ((((31 - width true 1) - width true 3) - width true 3) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk559 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [9]) 9 9 ((((31 - width true 1) - width true 3) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk560 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [10]) 9 10 ((((31 - width true 1) - width true 3) - width true 3) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk561 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [11]) 9 11 ((((31 - width true 1) - width true 3) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk562 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [12]) 9 12 ((((31 - width true 1) - width true 3) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk563 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [13]) 9 13 ((((31 - width true 1) - width true 3) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk564 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [14]) 9 14 ((((31 - width true 1) - width true 3) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk552 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [3]) 10 3 (((31 - width true 1) - width true 3) - width true 3) = true :=
  checkFrom_split true ((([] ++ [1]) ++ [3]) ++ [3]) 9 3 (((31 - width true 1) - width true 3) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk553
      · exact chk554
      · exact chk555
      · exact chk556
      · exact chk557
      · exact chk558
      · exact chk559
      · exact chk560
      · exact chk561
      · exact chk562
      · exact chk563
      · exact chk564
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk565 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [4]) 10 4 (((31 - width true 1) - width true 3) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk566 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [5]) 10 5 (((31 - width true 1) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk567 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [6]) 10 6 (((31 - width true 1) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk568 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [7]) 10 7 (((31 - width true 1) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk569 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [8]) 10 8 (((31 - width true 1) - width true 3) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk570 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [9]) 10 9 (((31 - width true 1) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk571 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [10]) 10 10 (((31 - width true 1) - width true 3) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk572 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [11]) 10 11 (((31 - width true 1) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk573 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [12]) 10 12 (((31 - width true 1) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk574 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [13]) 10 13 (((31 - width true 1) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk575 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [14]) 10 14 (((31 - width true 1) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk551 : checkFrom true (([] ++ [1]) ++ [3]) 11 3 ((31 - width true 1) - width true 3) = true :=
  checkFrom_split true (([] ++ [1]) ++ [3]) 10 3 ((31 - width true 1) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk552
      · exact chk565
      · exact chk566
      · exact chk567
      · exact chk568
      · exact chk569
      · exact chk570
      · exact chk571
      · exact chk572
      · exact chk573
      · exact chk574
      · exact chk575
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk576 : checkFrom true (([] ++ [1]) ++ [4]) 11 4 ((31 - width true 1) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk577 : checkFrom true (([] ++ [1]) ++ [5]) 11 5 ((31 - width true 1) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk578 : checkFrom true (([] ++ [1]) ++ [6]) 11 6 ((31 - width true 1) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk579 : checkFrom true (([] ++ [1]) ++ [7]) 11 7 ((31 - width true 1) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk580 : checkFrom true (([] ++ [1]) ++ [8]) 11 8 ((31 - width true 1) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk581 : checkFrom true (([] ++ [1]) ++ [9]) 11 9 ((31 - width true 1) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk582 : checkFrom true (([] ++ [1]) ++ [10]) 11 10 ((31 - width true 1) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk583 : checkFrom true (([] ++ [1]) ++ [11]) 11 11 ((31 - width true 1) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk584 : checkFrom true (([] ++ [1]) ++ [12]) 11 12 ((31 - width true 1) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk585 : checkFrom true (([] ++ [1]) ++ [13]) 11 13 ((31 - width true 1) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk586 : checkFrom true (([] ++ [1]) ++ [14]) 11 14 ((31 - width true 1) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk379 : checkFrom true ([] ++ [1]) 12 1 (31 - width true 1) = true :=
  checkFrom_split true ([] ++ [1]) 11 1 (31 - width true 1) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk380
      · exact chk512
      · exact chk551
      · exact chk576
      · exact chk577
      · exact chk578
      · exact chk579
      · exact chk580
      · exact chk581
      · exact chk582
      · exact chk583
      · exact chk584
      · exact chk585
      · exact chk586
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk589 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [2]) 10 2 (((31 - width true 2) - width true 2) - width true 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk590 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [3]) 10 3 (((31 - width true 2) - width true 2) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk591 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [4]) 10 4 (((31 - width true 2) - width true 2) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk592 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [5]) 10 5 (((31 - width true 2) - width true 2) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk593 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [6]) 10 6 (((31 - width true 2) - width true 2) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk594 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [7]) 10 7 (((31 - width true 2) - width true 2) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk595 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [8]) 10 8 (((31 - width true 2) - width true 2) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk596 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [9]) 10 9 (((31 - width true 2) - width true 2) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk597 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [10]) 10 10 (((31 - width true 2) - width true 2) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk598 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [11]) 10 11 (((31 - width true 2) - width true 2) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk599 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [12]) 10 12 (((31 - width true 2) - width true 2) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk600 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [13]) 10 13 (((31 - width true 2) - width true 2) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk601 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [14]) 10 14 (((31 - width true 2) - width true 2) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk588 : checkFrom true (([] ++ [2]) ++ [2]) 11 2 ((31 - width true 2) - width true 2) = true :=
  checkFrom_split true (([] ++ [2]) ++ [2]) 10 2 ((31 - width true 2) - width true 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk589
      · exact chk590
      · exact chk591
      · exact chk592
      · exact chk593
      · exact chk594
      · exact chk595
      · exact chk596
      · exact chk597
      · exact chk598
      · exact chk599
      · exact chk600
      · exact chk601
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk603 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [3]) 10 3 (((31 - width true 2) - width true 3) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk604 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [4]) 10 4 (((31 - width true 2) - width true 3) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk605 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [5]) 10 5 (((31 - width true 2) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk606 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [6]) 10 6 (((31 - width true 2) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk607 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [7]) 10 7 (((31 - width true 2) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk608 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [8]) 10 8 (((31 - width true 2) - width true 3) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk609 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [9]) 10 9 (((31 - width true 2) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk610 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [10]) 10 10 (((31 - width true 2) - width true 3) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk611 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [11]) 10 11 (((31 - width true 2) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk612 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [12]) 10 12 (((31 - width true 2) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk613 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [13]) 10 13 (((31 - width true 2) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk614 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [14]) 10 14 (((31 - width true 2) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk602 : checkFrom true (([] ++ [2]) ++ [3]) 11 3 ((31 - width true 2) - width true 3) = true :=
  checkFrom_split true (([] ++ [2]) ++ [3]) 10 3 ((31 - width true 2) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk603
      · exact chk604
      · exact chk605
      · exact chk606
      · exact chk607
      · exact chk608
      · exact chk609
      · exact chk610
      · exact chk611
      · exact chk612
      · exact chk613
      · exact chk614
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk615 : checkFrom true (([] ++ [2]) ++ [4]) 11 4 ((31 - width true 2) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk616 : checkFrom true (([] ++ [2]) ++ [5]) 11 5 ((31 - width true 2) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk617 : checkFrom true (([] ++ [2]) ++ [6]) 11 6 ((31 - width true 2) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk618 : checkFrom true (([] ++ [2]) ++ [7]) 11 7 ((31 - width true 2) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk619 : checkFrom true (([] ++ [2]) ++ [8]) 11 8 ((31 - width true 2) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk620 : checkFrom true (([] ++ [2]) ++ [9]) 11 9 ((31 - width true 2) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk621 : checkFrom true (([] ++ [2]) ++ [10]) 11 10 ((31 - width true 2) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk622 : checkFrom true (([] ++ [2]) ++ [11]) 11 11 ((31 - width true 2) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk623 : checkFrom true (([] ++ [2]) ++ [12]) 11 12 ((31 - width true 2) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk624 : checkFrom true (([] ++ [2]) ++ [13]) 11 13 ((31 - width true 2) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk625 : checkFrom true (([] ++ [2]) ++ [14]) 11 14 ((31 - width true 2) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk587 : checkFrom true ([] ++ [2]) 12 2 (31 - width true 2) = true :=
  checkFrom_split true ([] ++ [2]) 11 2 (31 - width true 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk588
      · exact chk602
      · exact chk615
      · exact chk616
      · exact chk617
      · exact chk618
      · exact chk619
      · exact chk620
      · exact chk621
      · exact chk622
      · exact chk623
      · exact chk624
      · exact chk625
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk629 : checkFrom true (((([] ++ [3]) ++ [3]) ++ [3]) ++ [3]) 9 3 ((((31 - width true 3) - width true 3) - width true 3) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk630 : checkFrom true (((([] ++ [3]) ++ [3]) ++ [3]) ++ [4]) 9 4 ((((31 - width true 3) - width true 3) - width true 3) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk631 : checkFrom true (((([] ++ [3]) ++ [3]) ++ [3]) ++ [5]) 9 5 ((((31 - width true 3) - width true 3) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk632 : checkFrom true (((([] ++ [3]) ++ [3]) ++ [3]) ++ [6]) 9 6 ((((31 - width true 3) - width true 3) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk633 : checkFrom true (((([] ++ [3]) ++ [3]) ++ [3]) ++ [7]) 9 7 ((((31 - width true 3) - width true 3) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk634 : checkFrom true (((([] ++ [3]) ++ [3]) ++ [3]) ++ [8]) 9 8 ((((31 - width true 3) - width true 3) - width true 3) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk635 : checkFrom true (((([] ++ [3]) ++ [3]) ++ [3]) ++ [9]) 9 9 ((((31 - width true 3) - width true 3) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk636 : checkFrom true (((([] ++ [3]) ++ [3]) ++ [3]) ++ [10]) 9 10 ((((31 - width true 3) - width true 3) - width true 3) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk637 : checkFrom true (((([] ++ [3]) ++ [3]) ++ [3]) ++ [11]) 9 11 ((((31 - width true 3) - width true 3) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk638 : checkFrom true (((([] ++ [3]) ++ [3]) ++ [3]) ++ [12]) 9 12 ((((31 - width true 3) - width true 3) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk639 : checkFrom true (((([] ++ [3]) ++ [3]) ++ [3]) ++ [13]) 9 13 ((((31 - width true 3) - width true 3) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk640 : checkFrom true (((([] ++ [3]) ++ [3]) ++ [3]) ++ [14]) 9 14 ((((31 - width true 3) - width true 3) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk628 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [3]) 10 3 (((31 - width true 3) - width true 3) - width true 3) = true :=
  checkFrom_split true ((([] ++ [3]) ++ [3]) ++ [3]) 9 3 (((31 - width true 3) - width true 3) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk629
      · exact chk630
      · exact chk631
      · exact chk632
      · exact chk633
      · exact chk634
      · exact chk635
      · exact chk636
      · exact chk637
      · exact chk638
      · exact chk639
      · exact chk640
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk641 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [4]) 10 4 (((31 - width true 3) - width true 3) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk642 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [5]) 10 5 (((31 - width true 3) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk643 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [6]) 10 6 (((31 - width true 3) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk644 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [7]) 10 7 (((31 - width true 3) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk645 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [8]) 10 8 (((31 - width true 3) - width true 3) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk646 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [9]) 10 9 (((31 - width true 3) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk647 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [10]) 10 10 (((31 - width true 3) - width true 3) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk648 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [11]) 10 11 (((31 - width true 3) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk649 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [12]) 10 12 (((31 - width true 3) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk650 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [13]) 10 13 (((31 - width true 3) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk651 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [14]) 10 14 (((31 - width true 3) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk627 : checkFrom true (([] ++ [3]) ++ [3]) 11 3 ((31 - width true 3) - width true 3) = true :=
  checkFrom_split true (([] ++ [3]) ++ [3]) 10 3 ((31 - width true 3) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk628
      · exact chk641
      · exact chk642
      · exact chk643
      · exact chk644
      · exact chk645
      · exact chk646
      · exact chk647
      · exact chk648
      · exact chk649
      · exact chk650
      · exact chk651
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk652 : checkFrom true (([] ++ [3]) ++ [4]) 11 4 ((31 - width true 3) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk653 : checkFrom true (([] ++ [3]) ++ [5]) 11 5 ((31 - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk654 : checkFrom true (([] ++ [3]) ++ [6]) 11 6 ((31 - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk655 : checkFrom true (([] ++ [3]) ++ [7]) 11 7 ((31 - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk656 : checkFrom true (([] ++ [3]) ++ [8]) 11 8 ((31 - width true 3) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk657 : checkFrom true (([] ++ [3]) ++ [9]) 11 9 ((31 - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk658 : checkFrom true (([] ++ [3]) ++ [10]) 11 10 ((31 - width true 3) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk659 : checkFrom true (([] ++ [3]) ++ [11]) 11 11 ((31 - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk660 : checkFrom true (([] ++ [3]) ++ [12]) 11 12 ((31 - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk661 : checkFrom true (([] ++ [3]) ++ [13]) 11 13 ((31 - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk662 : checkFrom true (([] ++ [3]) ++ [14]) 11 14 ((31 - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk626 : checkFrom true ([] ++ [3]) 12 3 (31 - width true 3) = true :=
  checkFrom_split true ([] ++ [3]) 11 3 (31 - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk627
      · exact chk652
      · exact chk653
      · exact chk654
      · exact chk655
      · exact chk656
      · exact chk657
      · exact chk658
      · exact chk659
      · exact chk660
      · exact chk661
      · exact chk662
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk663 : checkFrom true ([] ++ [4]) 12 4 (31 - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk664 : checkFrom true ([] ++ [5]) 12 5 (31 - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk665 : checkFrom true ([] ++ [6]) 12 6 (31 - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk666 : checkFrom true ([] ++ [7]) 12 7 (31 - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk667 : checkFrom true ([] ++ [8]) 12 8 (31 - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk668 : checkFrom true ([] ++ [9]) 12 9 (31 - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk669 : checkFrom true ([] ++ [10]) 12 10 (31 - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk670 : checkFrom true ([] ++ [11]) 12 11 (31 - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk671 : checkFrom true ([] ++ [12]) 12 12 (31 - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk672 : checkFrom true ([] ++ [13]) 12 13 (31 - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk673 : checkFrom true ([] ++ [14]) 12 14 (31 - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk335 : checkFrom true [] 13 0 31 = true :=
  checkFrom_split true [] 12 0 31 (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk336
      · exact chk379
      · exact chk587
      · exact chk626
      · exact chk663
      · exact chk664
      · exact chk665
      · exact chk666
      · exact chk667
      · exact chk668
      · exact chk669
      · exact chk670
      · exact chk671
      · exact chk672
      · exact chk673
    )

theorem profilesCheck (side : Bool) :
    (enumProfile side 13 0 31).all (profileOK side) = true := by
  have h : checkFrom side [] 13 0 31 = true := by
    cases side
    · exact chk1
    · exact chk335
  simpa [checkFrom] using h

theorem paymentsCheck : ∀ k : Fin 15,
    payment false k.val * (width true k.val : ℤ) +
      payment true k.val * (width false k.val : ℤ) ≤
      slotBudget + anchorBudget * (isAnchor k.val : ℤ) + costBudget * (cost k.val : ℤ) := by decide +kernel

theorem costBudget_nonneg : 0 ≤ costBudget := by decide +kernel

theorem finalBudget : 25 * (base false + base true) + 13 * slotBudget +
    5 * anchorBudget + 6 * costBudget < (80000 : ℤ) := by decide +kernel

theorem enumProfile_complete (side : Bool) (n lo cap : ℕ) (p : List ℕ)
    (hn : p.length ≤ n) (hlo : ∀ k ∈ p, lo ≤ k ∧ k < 15)
    (hs : p.Pairwise (· ≤ ·)) (hc : widths side p ≤ cap) :
    p ∈ enumProfile side n lo cap := by
  induction n generalizing p lo cap with
  | zero =>
    have hp : p = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    simp [hp, enumProfile]
  | succ n ih =>
    cases p with
    | nil => simp [enumProfile]
    | cons k tail =>
      have hk := hlo k (by simp)
      have hpair := List.pairwise_cons.mp hs
      have hc' : width side k + widths side tail ≤ cap := hc
      simp only [enumProfile, List.mem_cons, List.mem_flatMap, List.mem_range'_1, List.mem_map]
      right
      refine ⟨k, ⟨hk.1, by omega⟩, ?_⟩
      rw [ite_eq_left (by omega : width side k ≤ cap)]
      apply List.mem_map.mpr
      exact ⟨tail, ih k (cap-width side k) tail (by simpa using hn) (fun j hj =>
        ⟨hpair.1 j hj, (hlo j (by simp [hj])).2⟩) hpair.2 (by omega), rfl⟩

theorem parts_complete (n e lo : ℕ) (xs : List ℕ) (hn : xs.length ≤ n)
    (he : xs.sum = e) (hp : ∀ x ∈ xs, lo ≤ x) (hs : xs.Pairwise (· ≤ ·))
    (hlo : 0 < lo) : xs ∈ parts n e lo := by
  induction n generalizing e lo xs with
  | zero =>
    have hx : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    subst xs
    simp at he
    simp [parts, ← he]
  | succ n ih =>
    cases xs with
    | nil => simp at he; simp [← he, parts]
    | cons a as =>
      have ha := hp a (by simp)
      have hh : a + as.sum = e := he
      have hp' := List.pairwise_cons.mp hs
      rw [parts, ite_eq_right (by omega)]
      simp only [List.mem_flatMap, List.mem_range'_1, List.mem_map]
      exact ⟨a, ⟨ha, by omega⟩, as,
        ih (e-a) a as (by simpa using hn) (by omega) hp'.1 hp'.2 (by omega), rfl⟩

theorem foldr_min_mem (xs : List ℤ) (a x : ℤ) (h : x ∈ xs) :
    xs.foldr min a ≤ x := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

theorem minCharge_le (side : Bool) (p q : List ℕ) (r : ℕ)
    (hr : 1 < r) (hsub : q.Sublist p) (hl : q.length = r+1)
    (hw : widths (!side) q ≤ 31) :
    minCharge side p r ≤ signedCharge side q := by
  rw [minCharge, ite_eq_right (by omega)]
  apply foldr_min_mem
  exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨List.mem_sublists.mpr hsub, by simp [hl, hw]⟩, rfl⟩

theorem profile_bound (side : Bool) (p rs : List ℕ)
    (hlen : p.length ≤ 13) (hb : ∀ k ∈ p, k < 15) (hs : p.Pairwise (· ≤ ·))
    (hw₁ : 20 ≤ widths side p) (hw₂ : widths side p ≤ 31)
    (ha : tally isAnchor p ≤ 5) (hc : tally cost p ≤ 6)
    (he : rs.sum = widths side p - 20) (hpos : ∀ r ∈ rs, 0 < r) :
    1000 * score rs.sum (tally (fun r => r*r) rs) ≤
      ((base side + (p.map (payment side)).sum + (rs.map (minCharge side p)).sum : ℤ) : ℝ) := by
  have hprof := enumProfile_complete side 13 0 31 p hlen (fun k hk => ⟨Nat.zero_le _, hb k hk⟩) hs hw₂
  have hp := List.all_eq_true.mp (profilesCheck side) p hprof
  have hh : 20 ≤ widths side p ∧ tally isAnchor p ≤ 5 ∧ tally cost p ≤ 6 := ⟨hw₁, ha, hc⟩
  simp only [profileOK, ite_eq_left hh] at hp
  rw [← he] at hp
  apply scoreOK_sound
  have hlength (ls : List ℕ) (h : ∀ r ∈ ls, 0 < r) : ls.length ≤ ls.sum := by
    induction ls with
    | nil => simp
    | cons x xs ih =>
      have hx := h x (by simp)
      have hxs := ih (fun y hy => h y (by simp [hy]))
      simp only [List.length_cons, List.sum_cons]
      omega
  let ls := rs.mergeSort (fun a b => decide (a ≤ b))
  have hperm : ls.Perm rs := List.mergeSort_perm _ _
  have hls : ls.Pairwise (· ≤ ·) := by
    simpa only [decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
        (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
        (fun a b => by simp [le_total]) rs)
  have hx := parts_complete rs.sum rs.sum 1 ls
    (by rw [hperm.length_eq]; exact hlength rs hpos) hperm.sum_eq
    (fun r hr => hpos r (hperm.mem_iff.mp hr)) hls (by decide)
  have hh := List.all_eq_true.mp hp ls hx
  unfold tally at hh ⊢
  rw [(hperm.map _).sum_eq, (hperm.map _).sum_eq] at hh
  exact hh

def rawBits (i : Fin 25) (j : Fin 30) : Bool :=
  (([34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852,
    83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113,
    285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476,
    541132296, 545392688] : List ℕ).getD i.val 0).testBit j.val

def miss (i j : Ix) : Bool := decide ((j.1.val * i.1.val + j.2.val) % 5 ≠ i.2.val)
def dual (B : Ix → Ix → Bool) : Ix → Ix → Bool := fun i j => B j i

def geomCheck (B : Ix → Ix → Bool) : Bool :=
  let xs := List.finRange 5
  xs.all (fun a => xs.all (fun b =>
    let row := fun d => (xs.map (fun c => bit (B (a,b) (d,c)))).sum
    let pair := fun x y => (xs.map (fun d => (xs.map (fun c =>
      bit (B (a,b) (d,c)) * bit (B (x,y) (d,c)))).sum)).sum
    xs.all (fun d => row d == 4) &&
      xs.all (fun x => xs.all (fun y =>
        pair x y == (if a = x then if b = y then 20 else 15 else 16)))))


theorem sum_finRange {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset _ (List.nodup_finRange _)]
  congr 1
  ext i
  simp

theorem geomCheck_sound (B : Ix → Ix → Bool) (h : geomCheck B = true) : WellSpaced B := by
  constructor
  · rintro ⟨a,b⟩ d
    simp only [geomCheck, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true, beq_iff_eq] at h
    exact (sum_finRange _ _).symm.trans ((h a b).1 d)
  · rintro ⟨a,b⟩ ⟨x,y⟩
    simp only [geomCheck, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true, beq_iff_eq] at h
    have hh := (h a b).2 x y
    simp only [sum_finRange] at hh
    rw [Fintype.sum_prod_type, hh]
    by_cases ha : a = x <;> by_cases hb : b = y <;> simp [ha, hb]

theorem miss_good : WellSpaced miss := geomCheck_sound _ (by decide +kernel)
theorem dual_good : WellSpaced (dual miss) := geomCheck_sound _ (by decide +kernel)

def pointAt (t : Fin 6) (p : Ix) : Fin 25 :=
  if t.val = 5 then ⟨5*p.1.val+p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
  else
    ⟨5*p.2.val+(p.1.val + t.val*p.2.val)%5, by
      have := p.2.isLt
      omega⟩

def lineAt (t : Fin 6) (q : Ix) : Fin 30 :=
  let inv := ([0,1,3,2,4] : List ℕ).getD q.1.val 0
  if t.val = 5 then ⟨5*q.1.val+q.2.val, by have := q.1.isLt; have := q.2.isLt; omega⟩
  else if q.1.val = 0 then ⟨25+q.2.val, by have := q.2.isLt; omega⟩
  else ⟨5*((t.val+inv)%5)+(25-(inv*q.2.val)%5)%5, by omega⟩

theorem relabel_check : ∀ (t : Fin 6) (a b d c : Fin 5),
    rawBits (pointAt t (a,b)) (lineAt t (d,c)) = !(miss (a,b) (d,c)) := by
  decide +kernel

theorem point_check_inj : ∀ (t : Fin 6) (a b x y : Fin 5),
    pointAt t (a,b) = pointAt t (x,y) → (a,b) = (x,y) := by decide +kernel

theorem line_check_inj : ∀ (t : Fin 6) (a b x y : Fin 5),
    lineAt t (a,b) = lineAt t (x,y) → (a,b) = (x,y) := by decide +kernel

theorem point_check_surj : ∀ (t : Fin 6) (i : Fin 25),
    ∃ a b : Fin 5, pointAt t (a,b) = i := by decide +kernel

theorem line_check_surj : ∀ (t : Fin 6) (j : Fin 30), j.val / 5 ≠ t.val →
    ∃ a b : Fin 5, lineAt t (a,b) = j := by decide +kernel

theorem line_check_allowed : ∀ (t : Fin 6) (d c : Fin 5),
    (lineAt t (d,c)).val / 5 ≠ t.val := by decide +kernel

theorem valid_of_cover (B : Ix → Ix → Bool) (R C : Rects) (hc : GoodCover B R C)
    (k : Fin 13) (i j : Ix) (hi : i ∈ R k) (hj : j ∈ C k) : B i j = true := by
  apply (hc i j).mp
  exact Finset.card_pos.mpr ⟨k, by simp [selected, hi, hj]⟩

theorem dual_cover (B : Ix → Ix → Bool) (R C : Rects) (hc : GoodCover B R C) :
    GoodCover (dual B) C R := by
  intro i j
  have he : selected C R i j = selected R C j i := by ext k; simp [selected, and_comm]
  simpa only [dual, mult, he] using hc j i

set_option maxHeartbeats 1000000 in
theorem size_limits (B : Ix → Ix → Bool) (hB : WellSpaced B) (X Y : Finset Ix)
    (hv : ∀ i ∈ X, ∀ j ∈ Y, B i j = true) :
    (0 < X.card → Y.card ≤ 20) ∧ (2 ≤ X.card → Y.card ≤ 16) ∧ (3 ≤ X.card → Y.card ≤ 13) := by
  have size_le (f : Ix → ℕ) (hf : ∀ j ∈ Y, f j = 1) : Y.card ≤ ∑ j, f j := by
    rw [Finset.card_eq_sum_ones]
    calc
      _ = ∑ j ∈ Y, f j := Finset.sum_congr rfl (fun j hj => (hf j hj).symm)
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have common (i k : Ix) (hi : i ≠ k) : (∑ j, bit (B i j) * bit (B k j)) ≤ 16 := by
    rw [hB.2, ite_eq_right hi]
    split <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨i, hi⟩ := Finset.card_pos.mp h
    have ht := size_le (fun j => bit (B i j)) (fun j hj => by simp [hv i hi j hj, bit])
    rwa [sum_bit B hB] at ht
  · intro h
    obtain ⟨i, hi, k, hk, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
    have ht := size_le (fun j => bit (B i j) * bit (B k j)) (fun j hj => by
      simp [hv i hi j hj, hv k hk j hj, bit])
    exact ht.trans (common i k hne)
  · intro h
    obtain ⟨i, hi, k, hk, r, hr, hik, hir, hkr⟩ := Finset.two_lt_card.mp (by omega : 2 < X.card)
    have ht := size_le (fun j => bit (B i j) * bit (B k j) * bit (B r j)) (fun j hj => by
      simp [hv i hi j hj, hv k hk j hj, hv r hr j hj, bit])
    have hi (j : Ix) :
        bit (B i j) * bit (B k j) * bit (B r j) + bit (B i j) + bit (B k j) + bit (B r j) ≤
          1 + bit (B i j) * bit (B k j) + bit (B i j) * bit (B r j) + bit (B k j) * bit (B r j) := by
      cases B i j <;> cases B k j <;> cases B r j <;> decide
    have hh := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hi j)
    simp only [Finset.sum_add_distrib, sum_bit B hB, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, smul_eq_mul, mul_one] at hh
    have h1 := common i k hik
    have h2 := common i r hir
    have h3 := common k r hkr
    omega

theorem classify_check : ∀ r c : Fin 21,
    (2 ≤ r.val → c.val ≤ 16) → (2 ≤ c.val → r.val ≤ 16) →
    (3 ≤ r.val → c.val ≤ 13) → (3 ≤ c.val → r.val ≤ 13) →
    r.val * c.val ≤ 44 →
      (r.val*c.val = 44 ∨ r.val*c.val ≤ 42) ∧
      (36 ≤ r.val*c.val → ∃ s : Fin 15, width false s.val = r.val ∧ width true s.val = c.val) := by
  decide +kernel

theorem classify (B : Ix → Ix → Bool) (R C : Rects)
    (hB : WellSpaced B) (hD : WellSpaced (dual B)) (hc : GoodCover B R C)
    (k : Fin 13) (ha : area R C k ≤ 44) :
    (area R C k = 44 ∨ area R C k ≤ 42) ∧
      (36 ≤ area R C k → ∃ s : Fin 15,
        width false s.val = (R k).card ∧ width true s.val = (C k).card) := by
  by_cases h : area R C k = 0
  · simp [h]
  have hr : 0 < (R k).card := by
    by_contra! hz
    exact h (by simp [area, Nat.eq_zero_of_le_zero hz])
  have hq : 0 < (C k).card := by
    by_contra! hz
    exact h (by simp [area, Nat.eq_zero_of_le_zero hz])
  have hl := size_limits B hB (R k) (C k) (fun i hi j hj => valid_of_cover B R C hc k i j hi hj)
  have hu := size_limits (dual B) hD (C k) (R k) (fun j hj i hi =>
    valid_of_cover B R C hc k i j hi hj)
  exact classify_check ⟨(R k).card, by have := hu.1 hq; omega⟩
    ⟨(C k).card, by have := hl.1 hr; omega⟩ hl.2.1 hu.2.1 hl.2.2 hu.2.2 ha

theorem anchor_cost_check : ∀ k : Fin 15,
    isAnchor k.val = (if width false k.val * width true k.val = 44 then 1 else 0) ∧
    cost k.val = ((if width false k.val * width true k.val = 44 then 44 else 42) -
      width false k.val * width true k.val) := by decide +kernel

abbrev K := Fin 13
abbrev Sh := K → Fin 15

def ordered (sh : Sh) : List K :=
  (List.finRange 13).mergeSort (fun k k' => decide ((sh k).val ≤ (sh k').val))

theorem ordered_perm (sh : Sh) : (ordered sh).Perm (List.finRange 13) :=
  List.mergeSort_perm _ _

theorem ordered_pairwise (sh : Sh) :
    (ordered sh).Pairwise (fun k k' => (sh k).val ≤ (sh k').val) := by
  unfold ordered
  simpa only [decide_eq_true_eq] using
    (List.pairwise_mergeSort (le := fun k k' : K => decide ((sh k).val ≤ (sh k').val))
      (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b => by simp [le_total]) (List.finRange 13))

def sig (sh : Sh) (p : K → Prop) [DecidablePred p] : List ℕ :=
  ((ordered sh).filter (fun k => decide (p k))).map (fun k => (sh k).val)

theorem sig_lemmas (sh : Sh) (p : K → Prop) [DecidablePred p] :
    (sig sh p).length ≤ 13 ∧ (∀ n ∈ sig sh p, n < 15) ∧ (sig sh p).Pairwise (· ≤ ·) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [sig, List.length_map]
    exact (List.length_filter_le _ _).trans (by rw [(ordered_perm sh).length_eq, List.length_finRange])
  · intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact (sh k).isLt
  · rw [sig, List.pairwise_map]
    exact List.Pairwise.sublist List.filter_sublist (ordered_pairwise sh)

theorem sig_sum {M : Type*} [AddCommMonoid M] (sh : Sh) (p : K → Prop) [DecidablePred p]
    (f : ℕ → M) : ((sig sh p).map f).sum = ∑ k ∈ Finset.univ.filter p, f (sh k).val := by
  simp only [sig, List.map_map]
  rw [(((ordered_perm sh).filter (fun k => decide (p k))).map _).sum_eq,
    ← List.sum_toFinset _ ((List.nodup_finRange 13).filter _)]
  congr 1
  ext k
  simp

theorem sig_sub (sh : Sh) (p q : K → Prop) [DecidablePred p] [DecidablePred q]
    (he : ∀ k, p k → q k) : (sig sh p).Sublist (sig sh q) := by
  unfold sig
  apply List.Sublist.map
  have hh : (ordered sh).filter (fun k => decide (p k)) =
      ((ordered sh).filter (fun k => decide (q k))).filter (fun k => decide (p k)) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro k _
    by_cases hp : p k
    · simp [hp, he k hp]
    · simp [hp]
  rw [hh]
  exact List.filter_sublist

def localSig (sh : Sh) (P : Rects) (i : Ix) : List ℕ :=
  sig sh (fun k => i ∈ P k)

def cellSig (sh : Sh) (P Q : Rects) (i j : Ix) : List ℕ :=
  sig sh (fun k => i ∈ P k ∧ j ∈ Q k)

theorem cellSig_swap (sh : Sh) (P Q : Rects) (i j : Ix) :
    cellSig sh Q P j i = cellSig sh P Q i j := by
  unfold cellSig sig
  congr 1
  apply List.filter_congr
  intro k _
  simp [and_comm]

theorem mult_swap (P Q : Rects) (i j : Ix) : mult Q P j i = mult P Q i j := by
  unfold mult selected
  congr 1
  ext k
  simp [and_comm]

theorem excess_swap (B : Ix → Ix → Bool) (P Q : Rects) (i j : Ix) :
    excess (dual B) Q P j i = excess B P Q i j := by
  rw [excess, mult_swap]
  rfl

theorem cellSig_len (sh : Sh) (P Q : Rects) (i j : Ix) :
    (cellSig sh P Q i j).length = mult P Q i j := by
  have h := sig_sum sh (fun k => i ∈ P k ∧ j ∈ Q k) (fun _ => (1 : ℕ))
  simpa [cellSig, selected, mult, ← Finset.card_eq_sum_ones] using h

def entryCredit (side : Bool) (sh : Sh) (B : Ix → Ix → Bool) (P Q : Rects)
    (i j : Ix) : ℤ :=
  if 1 < excess B P Q i j then signedCharge side (cellSig sh P Q i j) else 0

def vertexCredit (side : Bool) (sh : Sh) (B : Ix → Ix → Bool) (P Q : Rects)
    (i : Ix) : ℤ :=
  base side + ((localSig sh P i).map (payment side)).sum +
    ∑ j, entryCredit side sh B P Q i j

noncomputable def positiveCells (z : Ix → ℕ) : List Ix :=
  ((Finset.univ : Finset Ix).filter (fun j => 0 < z j)).toList

theorem sum_positiveCells {M : Type*} [AddCommMonoid M] (z : Ix → ℕ) (f : Ix → M)
    (hf : ∀ j, z j = 0 → f j = 0) : ((positiveCells z).map f).sum = ∑ j, f j := by
  unfold positiveCells
  rw [← List.sum_toFinset _ (Finset.nodup_toList _)]
  simp only [Finset.toList_toFinset, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : 0 < z j
  · simp [h]
  · simpa [h] using (hf j (Nat.eq_zero_of_not_pos h)).symm

theorem local_widths (side : Bool) (sh : Sh) (B : Ix → Ix → Bool) (P Q : Rects)
    (hw : ∀ k, width side (sh k).val = (Q k).card)
    (hB : WellSpaced B) (hc : GoodCover B P Q) (i : Ix) :
    widths side (localSig sh P i) = 20 + exSum B P Q i := by
  unfold widths tally localSig
  rw [sig_sum, Finset.sum_filter]
  simp only [hw]
  rw [← mult_sum P Q i]
  simp_rw [mult_split B P Q hc i, Finset.sum_add_distrib, sum_bit B hB, exSum]

set_option maxHeartbeats 1000000 in
theorem local_bound (side : Bool) (sh : Sh) (B : Ix → Ix → Bool) (P Q : Rects)
    (hw : ∀ k, width side (sh k).val = (Q k).card)
    (hw' : ∀ k, width (!side) (sh k).val = (P k).card)
    (hB : WellSpaced B) (hD : WellSpaced (dual B)) (hc : GoodCover B P Q)
    (he : ∀ i, exSum B P Q i ≤ 11) (he' : ∀ i, exSum (dual B) Q P i ≤ 11)
    (ha : (∑ k, isAnchor (sh k).val) = 5) (hb : (∑ k, cost (sh k).val) ≤ 6)
    (i : Ix) :
    1000 * score (exSum B P Q i) (exQuad B P Q i) ≤ (vertexCredit side sh B P Q i : ℝ) := by
  let p := localSig sh P i
  let z := excess B P Q i
  let ls := positiveCells z
  let rs := ls.map z
  have hp : p.length ≤ 13 ∧ (∀ k ∈ p, k < 15) ∧ p.Pairwise (· ≤ ·) :=
    sig_lemmas sh (fun k => i ∈ P k)
  have hl : widths side p = 20 + exSum B P Q i := local_widths side sh B P Q hw hB hc i
  have hr : rs.sum = exSum B P Q i := sum_positiveCells z z (fun _ hz => hz)
  have hq : tally (fun r => r*r) rs = exQuad B P Q i := by
    unfold tally
    dsimp only [rs, ls]
    rw [List.map_map]
    exact sum_positiveCells z (fun j => z j * z j) (fun j hz => by simp [hz])
  have hp' : ∀ r ∈ rs, 0 < r := by
    intro r h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    simpa [ls, positiveCells] using hj
  have hcost (f : ℕ → ℕ) : tally f p ≤ ∑ k, f (sh k).val := by
    unfold tally p localSig
    rw [sig_sum]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hs := profile_bound side p rs hp.1 hp.2.1 hp.2.2
    (by omega) (by have := he i; omega)
    ((hcost isAnchor).trans (le_of_eq ha)) ((hcost cost).trans hb) (by omega) hp'
  rw [hr, hq] at hs
  refine hs.trans ?_
  apply Int.cast_le.mpr
  unfold vertexCredit
  change _ + (rs.map (minCharge side p)).sum ≤ _ + ∑ j, entryCredit side sh B P Q i j
  apply add_le_add_right
  dsimp only [rs]
  rw [List.map_map]
  calc
    _ ≤ (ls.map (entryCredit side sh B P Q i)).sum := by
      apply List.sum_le_sum
      intro j _
      by_cases h : 1 < z j
      · have hbit : B i j = true := by
          cases hh : B i j with
          | true => rfl
          | false =>
            have hz : z j = 0 := excess_support B P Q hc i j hh
            omega
        have hlen : (cellSig sh P Q i j).length = z j + 1 := by
          rw [cellSig_len, mult_split B P Q hc i j]
          simp [hbit, bit, z, Nat.add_comm]
        have hsub : (cellSig sh P Q i j).Sublist p :=
          sig_sub sh _ _ (fun _ h => h.1)
        have hsub' : (cellSig sh P Q i j).Sublist (localSig sh Q j) :=
          sig_sub sh _ _ (fun _ h => h.2)
        have hwc : widths (!side) (cellSig sh P Q i j) ≤ 31 := by
          have hle : widths (!side) (cellSig sh P Q i j) ≤ widths (!side) (localSig sh Q j) :=
            (hsub'.map (width (!side))).sum_le_sum (fun _ _ => Nat.zero_le _)
          rw [local_widths (!side) sh (dual B) Q P hw' hD (dual_cover B P Q hc) j] at hle
          have := he' j
          omega
        unfold entryCredit
        rw [ite_eq_left h]
        exact minCharge_le side p _ (z j) h hsub hlen hwc
      · have hh : z j ≤ 1 := by omega
        change minCharge side p (z j) ≤ entryCredit side sh B P Q i j
        unfold entryCredit minCharge
        rw [ite_eq_left hh, ite_eq_right h]
    _ = _ := sum_positiveCells z _ (fun j hj => by
      have hz : excess B P Q i j = 0 := hj
      simp [entryCredit, hz])

theorem total_vertex_payments (side : Bool) (sh : Sh) (P : Rects) :
    (∑ i, ((localSig sh P i).map (payment side)).sum) =
      ∑ k, payment side (sh k).val * ((P k).card : ℤ) := by
  simp only [localSig, sig_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_filter]
  simp [nsmul_eq_mul, mul_comm]

theorem cancel_credits (sh : Sh) (B : Ix → Ix → Bool) (P Q : Rects) :
    (∑ i, ∑ j, entryCredit true sh B P Q i j) +
    (∑ j, ∑ i, entryCredit false sh (dual B) Q P j i) = 0 := by
  rw [Finset.sum_comm (f := fun j i => entryCredit false sh (dual B) Q P j i),
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  simp only [entryCredit, cellSig_swap, excess_swap, signedCharge, Bool.true_eq_false,
    ite_false, ite_true]
  split <;> simp

set_option maxHeartbeats 1000000 in
theorem normalized_impossible (B : Ix → Ix → Bool) (R C : Rects)
    (hB : WellSpaced B) (hD : WellSpaced (dual B)) (hc : GoodCover B R C)
    (ha : ∀ k, area R C k ≤ 44)
    (h4 : (Finset.univ.filter (fun k => area R C k = 44)).card = 5) : False := by
  let cap : K → ℕ := fun k => if area R C k = 44 then 44 else 42
  have hcap (k : K) : area R C k ≤ cap k := by
    rcases (classify B R C hB hD hc k (ha k)).1 with h | h
    · simp [cap, h]
    · have hn : area R C k ≠ 44 := by omega
      simpa [cap, hn] using h
  have hbase : (∑ k, cap k) = 556 := by
    have h (k : K) : cap k = 42 + 2 * (if area R C k = 44 then 1 else 0) := by
      unfold cap
      split <;> simp_all
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, h4,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    decide
  have hs : (∑ k, area R C k) ≤ 556 := hbase ▸ Finset.sum_le_sum (fun k _ => hcap k)
  have hx := area_split B R C hB hc
  have hm : (∑ i, exSum B R C i) ≤ 56 := by omega
  obtain ⟨hl, hr⟩ := high_control B R C hB hc hm
  let hc' := dual_cover B R C hc
  have hs' : (∑ k, area C R k) = ∑ k, area R C k := by simp [area, Nat.mul_comm]
  have hx' := area_split (dual B) C R hD hc'
  rw [hs'] at hx'
  have hm' : (∑ i, exSum (dual B) C R i) ≤ 56 := by omega
  obtain ⟨_, hr'⟩ := high_control (dual B) C R hD hc' hm'
  have hspent : (∑ k, (cap k - area R C k)) ≤ 6 := by
    have hh : (∑ k, area R C k) + (∑ k, (cap k - area R C k)) = 556 := by
      rw [← Finset.sum_add_distrib, ← hbase]
      exact Finset.sum_congr rfl (fun k _ => Nat.add_sub_of_le (hcap k))
    omega
  have hlarge (k : K) : 36 ≤ area R C k := by
    have hh : cap k - area R C k ≤ ∑ k, (cap k - area R C k) :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (cap j - area R C j)) (Finset.mem_univ k)
    have hck : 42 ≤ cap k := by unfold cap; split <;> omega
    omega
  choose sh hw using (fun k => (classify B R C hB hD hc k (ha k)).2 (hlarge k))
  have harea (k : K) : width false (sh k).val * width true (sh k).val = area R C k := by
    rw [(hw k).1, (hw k).2, area]
  have hshA : (∑ k, isAnchor (sh k).val) = 5 := by
    have hpt (k : K) : isAnchor (sh k).val = if area R C k = 44 then 1 else 0 := by
      have hh := (anchor_cost_check (sh k)).1
      by_cases h : area R C k = 44
      · rw [ite_eq_left h]
        simpa only [ite_eq_left ((harea k).trans h)] using hh
      · rw [ite_eq_right h]
        have hn : width false (sh k).val * width true (sh k).val ≠ 44 := fun h' => h ((harea k).symm.trans h')
        simpa only [ite_eq_right hn] using hh
    simp_rw [hpt, ← Finset.card_filter, h4]
  have hshC : (∑ k, cost (sh k).val) ≤ 6 := by
    have hpt (k : K) : cost (sh k).val = cap k - area R C k := by
      have hh := (anchor_cost_check (sh k)).2
      unfold cap
      by_cases h : area R C k = 44
      · rw [ite_eq_left h]
        rw [ite_eq_left ((harea k).trans h), harea k] at hh
        exact hh
      · rw [ite_eq_right h]
        have hn : width false (sh k).val * width true (sh k).val ≠ 44 := fun h' => h ((harea k).symm.trans h')
        rw [ite_eq_right hn, harea k] at hh
        exact hh
    simp_rw [hpt]
    exact hspent
  have hbR := row_error_bound B R C hB hc
  have hbC := row_error_bound (dual B) C R hD hc'
  have htR := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    local_bound true sh B R C (fun k => (hw k).2) (fun k => (hw k).1)
      hB hD hc hr hr' hshA hshC i)
  have htC := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    local_bound false sh (dual B) C R (fun k => (hw k).1) (fun k => (hw k).2)
      hD hB hc' hr' hr hshA hshC i)
  simp only [← Finset.mul_sum, ← Int.cast_sum] at htR htC
  have hhR : (40000 : ℤ) ≤ ∑ i, vertexCredit true sh B R C i := by
    exact_mod_cast (show (40000 : ℝ) ≤ ((∑ i, vertexCredit true sh B R C i : ℤ) : ℝ) by linarith)
  have hhC : (40000 : ℤ) ≤ ∑ i, vertexCredit false sh (dual B) C R i := by
    exact_mod_cast (show (40000 : ℝ) ≤ ((∑ i, vertexCredit false sh (dual B) C R i : ℤ) : ℝ) by linarith)
  have hh : (80000 : ℤ) ≤
      (∑ i, vertexCredit true sh B R C i) + ∑ j, vertexCredit false sh (dual B) C R j := by omega
  have hshAI : (∑ k, (isAnchor (sh k).val : ℤ)) = 5 := by exact_mod_cast hshA
  have hshCI : (∑ k, (cost (sh k).val : ℤ)) ≤ 6 := by exact_mod_cast hshC
  have hpay : (∑ k, (payment false (sh k).val * ((C k).card : ℤ) +
      payment true (sh k).val * ((R k).card : ℤ))) ≤
      13 * slotBudget + 5 * anchorBudget + 6 * costBudget := by
    have ht := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => paymentsCheck (sh k))
    simp only [(hw _).1, (hw _).2, Finset.sum_add_distrib, ← Finset.mul_sum,
      hshAI, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
    rw [Finset.sum_add_distrib]
    have hcb := mul_le_mul_of_nonneg_left hshCI costBudget_nonneg
    push_cast at ht
    linarith
  have hcard : Fintype.card Ix = 25 := by decide
  simp only [vertexCredit, Finset.sum_add_distrib, total_vertex_payments, Finset.sum_const,
    Finset.card_univ, hcard, nsmul_eq_mul] at hh
  rw [Finset.sum_add_distrib] at hpay
  have hcan := cancel_credits sh B R C
  have hf := finalBudget
  rw [mul_add] at hf
  norm_num1 at hh
  linarith only [hh, hpay, hcan, hf]

theorem pullback_card {α : Type*} [DecidableEq α] (f : Ix → α)
    (hf : Function.Injective f) (S : Finset α) (hs : ∀ a ∈ S, ∃ i, f i = a) :
    (Finset.univ.filter (fun i => f i ∈ S)).card = S.card := by
  apply Finset.card_bij (fun a _ => f a)
  · intro a ha
    exact (Finset.mem_filter.mp ha).2
  · intro a _ b _ h
    exact hf h
  · intro a ha
    obtain ⟨i, hi⟩ := hs a ha
    exact ⟨i, by simp [hi, ha], hi⟩

set_option maxHeartbeats 1000000 in
theorem raw_impossible (t : Fin 6) (R : K → Finset (Fin 25)) (C : K → Finset (Fin 30))
    (hR : ∀ k i, i ∈ R k → ∀ j ∈ C k, rawBits i j = false)
    (hC : ∀ k j, j ∈ C k → j.val / 5 ≠ t.val)
    (hcover : ∀ i j, j.val / 5 ≠ t.val → rawBits i j = false → ∃ k, i ∈ R k ∧ j ∈ C k)
    (ha : ∀ k, (R k).card * (C k).card ≤ 44)
    (h4 : (Finset.univ.filter (fun k => (R k).card * (C k).card = 44)).card = 5) : False := by
  let P : Rects := fun k => Finset.univ.filter (fun i => pointAt t i ∈ R k)
  let Q : Rects := fun k => Finset.univ.filter (fun j => lineAt t j ∈ C k)
  have hP (k : K) : (P k).card = (R k).card := by
    apply pullback_card
    · rintro ⟨a,b⟩ ⟨x,y⟩ h
      exact point_check_inj t a b x y h
    · intro a _
      obtain ⟨x,y,h⟩ := point_check_surj t a
      exact ⟨(x,y),h⟩
  have hQ (k : K) : (Q k).card = (C k).card := by
    apply pullback_card
    · rintro ⟨a,b⟩ ⟨x,y⟩ h
      exact line_check_inj t a b x y h
    · intro a ha
      obtain ⟨x,y,h⟩ := line_check_surj t a (hC k a ha)
      exact ⟨(x,y),h⟩
  have hc : GoodCover miss P Q := by
    rintro ⟨a,b⟩ ⟨d,c⟩
    have hh := relabel_check t a b d c
    constructor
    · intro hp
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hp
      simp only [selected, P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hz := hR k _ hk.1 _ hk.2
      rw [hz] at hh
      cases h : miss (a,b) (d,c) <;> simp [h] at hh ⊢
    · intro h
      have hz : rawBits (pointAt t (a,b)) (lineAt t (d,c)) = false := by simp [hh, h]
      obtain ⟨k, hkR, hkC⟩ := hcover _ _ (line_check_allowed t d c) hz
      exact Finset.card_pos.mpr ⟨k, by simp [selected, P, Q, hkR, hkC]⟩
  exact normalized_impossible miss P Q miss_good dual_good hc
    (by simpa only [area, hP, hQ] using ha) (by simpa only [area, hP, hQ] using h4)

end AG25.Capped5


theorem AG25.Capped5 : (∀ (t : Fin 6) (R : Fin 13 → Finset (Fin 25)) (C : Fin 13 → Finset (Fin 30)), (∀ (k : Fin 13) (i : Fin 25), (i ∈ R k ↔ ∀ j ∈ C k, ((([34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688] : List ℕ).getD i.val 0).testBit j.val = false))) → (∀ (k : Fin 13) (j : Fin 30), (j ∈ C k ↔ (j.val / 5 ≠ t.val ∧ ∀ i ∈ R k, ((([34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688] : List ℕ).getD i.val 0).testBit j.val = false)))) → (∀ (i : Fin 25) (j : Fin 30), j.val / 5 ≠ t.val → ((([34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688] : List ℕ).getD i.val 0).testBit j.val = false) → ∃ k : Fin 13, i ∈ R k ∧ j ∈ C k) → (∀ k : Fin 13, (R k).card * (C k).card ≤ 44) → (Finset.univ.filter (fun k : Fin 13 => (R k).card * (C k).card = 44)).card ≠ 5) := by
  intro t R C hR hC hcover ha h4
  exact AG25.Capped5.raw_impossible t R C
    (fun k i hi => (hR k i).1 hi) (fun k j hj => ((hC k j).1 hj).1) hcover ha h4
