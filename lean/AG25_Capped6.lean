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

namespace AG25.Capped6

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
    ∀ e : Fin 59, scoreOK e.val (e.val*e.val) (806 * (e.val : ℤ)) = true := by decide +kernel

theorem high_check : ∀ e : Fin 59, 14 ≤ e.val →
    scoreOK e.val (e.val*e.val) (39999 - 806 * (58 - (e.val : ℤ))) = true := by decide +kernel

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
    (hc : GoodCover B R C) (hw : (∑ i, exSum B R C i) ≤ 58) :
    50 ≤ (∑ i, exSum B R C i) ∧ ∀ i, exSum B R C i ≤ 13 := by
  let e := exSum B R C
  let q := exQuad B R C
  have he54 (i : Ix) : e i ≤ 58 :=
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
    have hi9 : 14 ≤ e i := by dsimp [e]; omega
    have hs := scoreOK_sound (high_check ⟨e i, by have := he54 i; omega⟩ hi9)
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hs
    have hh : ∀ j : Ix, 1000 * score (e j) (q j) ≤ 806 * (e j : ℝ) -
        (if j = i then 6749 else 0) := by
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
    have hw' : ((∑ i, e i : ℕ) : ℝ) ≤ 58 := by exact_mod_cast hw
    linarith

def shapes : List (ℕ × ℕ) := [(4, 11), (11, 4), (6, 7), (7, 6), (4, 10), (5, 8), (8, 5), (10, 4), (3, 13), (13, 3), (3, 12), (4, 9), (6, 6), (9, 4), (12, 3), (5, 7), (7, 5)]

def coeffs : List ℤ := [-9687, 1938, 5433, 2931, 3777, 2090, 2857, 4372, 5131, 1826, 6482, 1936, 2279, 3268, 4488, 6315, 3138, 3714, -9687, 5433, 1938, 3777, 2931, 5189, 4065, 2550, 2266, 6482, 1826, 5814, 4832, 3426, 2235, 1826, 3624, 3272, 43180, -130, 2]

def chargeCode (code : ℕ) : ℤ :=
  if code < 4580184064 then
    if code < 17833984 then
      if code < 1049089 then
        if code < 8464 then
          if code < 4113 then
            if code < 289 then
              if code < 258 then
                if code < 33 then
                  if code < 18 then
                    if code == 3 then (-617) else 0
                  else
                    if code == 18 then (-246) else 0
                else
                  if code < 48 then
                    if code == 33 then (246) else 0
                  else
                    if code == 48 then (617) else 0
              else
                if code < 274 then
                  if code < 273 then
                    if code == 258 then (-617) else 0
                  else
                    if code == 273 then (153) else 0
                else
                  if code < 288 then
                    if code == 274 then (-153) else 0
                  else
                    if code == 288 then (401) else 0
            else
              if code < 768 then
                if code < 528 then
                  if code < 513 then
                    if code == 289 then (-303) else 0
                  else
                    if code == 513 then (-568) else 0
                else
                  if code < 529 then
                    if code == 528 then (-130) else 0
                  else
                    if code == 529 then (-762) else 0
              else
                if code < 1024 then
                  if code < 784 then
                    if code == 768 then (-568) else 0
                  else
                    if code == 784 then (530) else 0
                else
                  if code < 4098 then
                    if code == 1024 then (-1011) else 0
                  else
                    if code == 4098 then (-401) else 0
          else
            if code < 4609 then
              if code < 4353 then
                if code < 4128 then
                  if code < 4114 then
                    if code == 4113 then (-153) else 0
                  else
                    if code == 4114 then (303) else 0
                else
                  if code < 4129 then
                    if code == 4128 then (617) else 0
                  else
                    if code == 4129 then (153) else 0
              else
                if code < 4369 then
                  if code < 4368 then
                    if code == 4353 then (-69) else 0
                  else
                    if code == 4368 then (153) else 0
                else
                  if code < 4608 then
                    if code == 4369 then (704) else 0
                  else
                    if code == 4608 then (-300) else 0
            else
              if code < 8208 then
                if code < 4864 then
                  if code < 4624 then
                    if code == 4609 then (-470) else 0
                  else
                    if code == 4624 then (-362) else 0
                else
                  if code < 8193 then
                    if code == 4864 then (505) else 0
                  else
                    if code == 8193 then (130) else 0
              else
                if code < 8448 then
                  if code < 8209 then
                    if code == 8208 then (568) else 0
                  else
                    if code == 8209 then (762) else 0
                else
                  if code < 8449 then
                    if code == 8448 then (175) else 0
                  else
                    if code == 8449 then (362) else 0
        else
          if code < 70144 then
            if code < 65568 then
              if code < 12544 then
                if code < 12288 then
                  if code < 8704 then
                    if code == 8464 then (470) else 0
                  else
                    if code == 8704 then (468) else 0
                else
                  if code < 12289 then
                    if code == 12288 then (568) else 0
                  else
                    if code == 12289 then (-530) else 0
              else
                if code < 65538 then
                  if code < 16384 then
                    if code == 12544 then (-505) else 0
                  else
                    if code == 16384 then (1011) else 0
                else
                  if code < 65553 then
                    if code == 65538 then (-464) else 0
                  else
                    if code == 65553 then (-355) else 0
            else
              if code < 66064 then
                if code < 65809 then
                  if code < 65793 then
                    if code == 65568 then (297) else 0
                  else
                    if code == 65793 then (-551) else 0
                else
                  if code < 66048 then
                    if code == 65809 then (-1) else 0
                  else
                    if code == 66048 then (-416) else 0
              else
                if code < 69664 then
                  if code < 69633 then
                    if code == 66064 then (467) else 0
                  else
                    if code == 69633 then (-498) else 0
                else
                  if code < 69904 then
                    if code == 69664 then (64) else 0
                  else
                    if code == 69904 then (-692) else 0
          else
            if code < 135168 then
              if code < 77824 then
                if code < 73744 then
                  if code < 73728 then
                    if code == 70144 then (-318) else 0
                  else
                    if code == 73728 then (248) else 0
                else
                  if code < 73984 then
                    if code == 73744 then (813) else 0
                  else
                    if code == 73984 then (-730) else 0
              else
                if code < 131088 then
                  if code < 131073 then
                    if code == 77824 then (612) else 0
                  else
                    if code == 131073 then (-312) else 0
                else
                  if code < 131328 then
                    if code == 131088 then (-247) else 0
                  else
                    if code == 131328 then (-312) else 0
            else
              if code < 1048608 then
                if code < 1048578 then
                  if code < 196608 then
                    if code == 135168 then (-415) else 0
                  else
                    if code == 196608 then (-159) else 0
                else
                  if code < 1048593 then
                    if code == 1048578 then (-79) else 0
                  else
                    if code == 1048593 then (-11) else 0
              else
                if code < 1048848 then
                  if code < 1048833 then
                    if code == 1048608 then (554) else 0
                  else
                    if code == 1048833 then (-403) else 0
                else
                  if code < 1048864 then
                    if code == 1048848 then (-79) else 0
                  else
                    if code < 1049088 then
                      if code == 1048864 then (330) else 0
                    else
                      if code == 1049088 then (226) else 0
      else
        if code < 16777489 then
          if code < 2097168 then
            if code < 1056769 then
              if code < 1052688 then
                if code < 1049344 then
                  if code < 1049104 then
                    if code == 1049089 then (-1096) else 0
                  else
                    if code == 1049104 then (-539) else 0
                else
                  if code < 1052673 then
                    if code == 1049344 then (-919) else 0
                  else
                    if code == 1052673 then (-290) else 0
              else
                if code < 1052928 then
                  if code < 1052689 then
                    if code == 1052688 then (427) else 0
                  else
                    if code == 1052689 then (-577) else 0
                else
                  if code < 1052944 then
                    if code == 1052928 then (-69) else 0
                  else
                    if code == 1052944 then (787) else 0
            else
              if code < 1114384 then
                if code < 1060864 then
                  if code < 1056784 then
                    if code == 1056769 then (301) else 0
                  else
                    if code == 1056784 then (195) else 0
                else
                  if code < 1114128 then
                    if code == 1060864 then (-190) else 0
                  else
                    if code == 1114128 then (107) else 0
              else
                if code < 1179648 then
                  if code < 1118224 then
                    if code == 1114384 then (416) else 0
                  else
                    if code == 1118224 then (-803) else 0
                else
                  if code < 2097153 then
                    if code == 1179648 then (324) else 0
                  else
                    if code == 2097153 then (227) else 0
          else
            if code < 2105344 then
              if code < 2101248 then
                if code < 2097408 then
                  if code < 2097184 then
                    if code == 2097168 then (100) else 0
                  else
                    if code == 2097184 then (54) else 0
                else
                  if code < 2097424 then
                    if code == 2097408 then (-483) else 0
                  else
                    if code == 2097424 then (813) else 0
              else
                if code < 2101264 then
                  if code < 2101249 then
                    if code == 2101248 then (238) else 0
                  else
                    if code == 2101249 then (888) else 0
                else
                  if code < 2101504 then
                    if code == 2101264 then (-260) else 0
                  else
                    if code == 2101504 then (-734) else 0
            else
              if code < 16777218 then
                if code < 3145728 then
                  if code < 2162688 then
                    if code == 2105344 then (-738) else 0
                  else
                    if code == 2162688 then (-418) else 0
                else
                  if code < 3145744 then
                    if code == 3145728 then (-187) else 0
                  else
                    if code == 3145744 then (762) else 0
              else
                if code < 16777248 then
                  if code < 16777233 then
                    if code == 16777218 then (-452) else 0
                  else
                    if code == 16777233 then (-18) else 0
                else
                  if code < 16777473 then
                    if code == 16777248 then (386) else 0
                  else
                    if code < 16777488 then
                      if code == 16777473 then (-121) else 0
                    else
                      if code == 16777488 then (104) else 0
        else
          if code < 16843008 then
            if code < 16781569 then
              if code < 16781313 then
                if code < 16777744 then
                  if code < 16777729 then
                    if code == 16777489 then (679) else 0
                  else
                    if code == 16777729 then (112) else 0
                else
                  if code < 16777984 then
                    if code == 16777744 then (6) else 0
                  else
                    if code == 16777984 then (-701) else 0
              else
                if code < 16781328 then
                  if code < 16781314 then
                    if code == 16781313 then (386) else 0
                  else
                    if code == 16781314 then (-23) else 0
                else
                  if code < 16781568 then
                    if code == 16781328 then (505) else 0
                  else
                    if code == 16781568 then (104) else 0
            else
              if code < 16785424 then
                if code < 16785408 then
                  if code < 16781824 then
                    if code == 16781569 then (-684) else 0
                  else
                    if code == 16781824 then (-494) else 0
                else
                  if code < 16785409 then
                    if code == 16785408 then (337) else 0
                  else
                    if code == 16785409 then (692) else 0
              else
                if code < 16789504 then
                  if code < 16785664 then
                    if code == 16785424 then (1172) else 0
                  else
                    if code == 16785664 then (-129) else 0
                else
                  if code < 16842753 then
                    if code == 16789504 then (1022) else 0
                  else
                    if code == 16842753 then (-369) else 0
          else
            if code < 17825808 then
              if code < 16847104 then
                if code < 16843264 then
                  if code < 16843024 then
                    if code == 16843008 then (-90) else 0
                  else
                    if code == 16843024 then (730) else 0
                else
                  if code < 16846864 then
                    if code == 16843264 then (-885) else 0
                  else
                    if code == 16846864 then (-368) else 0
              else
                if code < 16908288 then
                  if code < 16850944 then
                    if code == 16847104 then (-920) else 0
                  else
                    if code == 16850944 then (768) else 0
                else
                  if code < 16908304 then
                    if code == 16908288 then (184) else 0
                  else
                    if code == 16908304 then (767) else 0
            else
              if code < 17826064 then
                if code < 17826048 then
                  if code < 17825809 then
                    if code == 17825808 then (197) else 0
                  else
                    if code == 17825809 then (-725) else 0
                else
                  if code < 17826049 then
                    if code == 17826048 then (-254) else 0
                  else
                    if code == 17826049 then (50) else 0
              else
                if code < 17829889 then
                  if code < 17826304 then
                    if code == 17826064 then (-270) else 0
                  else
                    if code == 17826304 then (625) else 0
                else
                  if code < 17829904 then
                    if code == 17829889 then (883) else 0
                  else
                    if code < 17830144 then
                      if code == 17829904 then (563) else 0
                    else
                      if code == 17830144 then (729) else 0
    else
      if code < 270532624 then
        if code < 268435714 then
          if code < 33620224 then
            if code < 33554689 then
              if code < 19922944 then
                if code < 17895424 then
                  if code < 17891344 then
                    if code == 17833984 then (-237) else 0
                  else
                    if code == 17891344 then (-645) else 0
                else
                  if code < 18874384 then
                    if code == 17895424 then (-699) else 0
                  else
                    if code == 18874384 then (960) else 0
              else
                if code < 33554448 then
                  if code < 33554434 then
                    if code == 19922944 then (-703) else 0
                  else
                    if code == 33554434 then (559) else 0
                else
                  if code < 33554688 then
                    if code == 33554448 then (386) else 0
                  else
                    if code == 33554688 then (-127) else 0
            else
              if code < 33558529 then
                if code < 33554944 then
                  if code < 33554704 then
                    if code == 33554689 then (567) else 0
                  else
                    if code == 33554704 then (-385) else 0
                else
                  if code < 33558528 then
                    if code == 33554944 then (960) else 0
                  else
                    if code == 33558528 then (337) else 0
              else
                if code < 33619969 then
                  if code < 33558784 then
                    if code == 33558529 then (-506) else 0
                  else
                    if code == 33558784 then (938) else 0
                else
                  if code < 33619984 then
                    if code == 33619969 then (712) else 0
                  else
                    if code == 33619984 then (-167) else 0
          else
            if code < 35651584 then
              if code < 34603009 then
                if code < 33685504 then
                  if code < 33624064 then
                    if code == 33620224 then (643) else 0
                  else
                    if code == 33624064 then (-371) else 0
                else
                  if code < 34603008 then
                    if code == 33685504 then (864) else 0
                  else
                    if code == 34603008 then (197) else 0
              else
                if code < 34607104 then
                  if code < 34603264 then
                    if code == 34603009 then (-653) else 0
                  else
                    if code == 34603264 then (-448) else 0
                else
                  if code < 34668544 then
                    if code == 34607104 then (-36) else 0
                  else
                    if code == 34668544 then (-897) else 0
            else
              if code < 51380224 then
                if code < 50331904 then
                  if code < 50331649 then
                    if code == 35651584 then (-376) else 0
                  else
                    if code == 50331649 then (-302) else 0
                else
                  if code < 50397184 then
                    if code == 50331904 then (-443) else 0
                  else
                    if code == 50397184 then (1110) else 0
              else
                if code < 268435488 then
                  if code < 268435458 then
                    if code == 51380224 then (1112) else 0
                  else
                    if code == 268435458 then (-355) else 0
                else
                  if code < 268435713 then
                    if code == 268435488 then (289) else 0
                  else
                    if code == 268435713 then (58) else 0
        else
          if code < 268501264 then
            if code < 268440064 then
              if code < 268436224 then
                if code < 268435968 then
                  if code < 268435728 then
                    if code == 268435714 then (-123) else 0
                  else
                    if code == 268435728 then (-323) else 0
                else
                  if code < 268435969 then
                    if code == 268435968 then (-457) else 0
                  else
                    if code == 268435969 then (-871) else 0
              else
                if code < 268439808 then
                  if code < 268439568 then
                    if code == 268436224 then (-788) else 0
                  else
                    if code == 268439568 then (537) else 0
                else
                  if code < 268439809 then
                    if code == 268439808 then (-69) else 0
                  else
                    if code == 268439809 then (-910) else 0
            else
              if code < 268500993 then
                if code < 268443649 then
                  if code < 268443648 then
                    if code == 268440064 then (-690) else 0
                  else
                    if code == 268443648 then (240) else 0
                else
                  if code < 268443904 then
                    if code == 268443649 then (-554) else 0
                  else
                    if code == 268443904 then (143) else 0
              else
                if code < 268501009 then
                  if code < 268501008 then
                    if code == 268500993 then (-203) else 0
                  else
                    if code == 268501008 then (-31) else 0
                else
                  if code < 268501248 then
                    if code == 268501009 then (-729) else 0
                  else
                    if code == 268501248 then (-323) else 0
          else
            if code < 269488128 then
              if code < 269484048 then
                if code < 268566528 then
                  if code < 268501504 then
                    if code == 268501264 then (-606) else 0
                  else
                    if code == 268501504 then (302) else 0
                else
                  if code < 268566544 then
                    if code == 268566528 then (-50) else 0
                  else
                    if code == 268566544 then (702) else 0
              else
                if code < 269484304 then
                  if code < 269484288 then
                    if code == 269484048 then (100) else 0
                  else
                    if code == 269484288 then (-69) else 0
                else
                  if code < 269484544 then
                    if code == 269484304 then (2) else 0
                  else
                    if code == 269484544 then (-703) else 0
            else
              if code < 269549568 then
                if code < 269488384 then
                  if code < 269488129 then
                    if code == 269488128 then (100) else 0
                  else
                    if code == 269488129 then (-686) else 0
                else
                  if code < 269492224 then
                    if code == 269488384 then (-729) else 0
                  else
                    if code == 269492224 then (968) else 0
              else
                if code < 269549824 then
                  if code < 269549569 then
                    if code == 269549568 then (-220) else 0
                  else
                    if code == 269549569 then (-32) else 0
                else
                  if code < 269553664 then
                    if code == 269549824 then (-887) else 0
                  else
                    if code < 270532608 then
                      if code == 269553664 then (688) else 0
                    else
                      if code == 270532608 then (-256) else 0
      else
        if code < 4294967808 then
          if code < 286261504 then
            if code < 285213184 then
              if code < 285212673 then
                if code < 270536704 then
                  if code < 270532864 then
                    if code == 270532624 then (1182) else 0
                  else
                    if code == 270532864 then (648) else 0
                else
                  if code < 271581184 then
                    if code == 270536704 then (-424) else 0
                  else
                    if code == 271581184 then (-844) else 0
              else
                if code < 285212689 then
                  if code < 285212688 then
                    if code == 285212673 then (58) else 0
                  else
                    if code == 285212688 then (58) else 0
                else
                  if code < 285212929 then
                    if code == 285212689 then (-126) else 0
                  else
                    if code == 285212929 then (899) else 0
            else
              if code < 285282304 then
                if code < 285278224 then
                  if code < 285216769 then
                    if code == 285213184 then (-322) else 0
                  else
                    if code == 285216769 then (-350) else 0
                else
                  if code < 285278464 then
                    if code == 285278224 then (105) else 0
                  else
                    if code == 285278464 then (-651) else 0
              else
                if code < 286261248 then
                  if code < 285343744 then
                    if code == 285282304 then (911) else 0
                  else
                    if code == 285343744 then (-852) else 0
                else
                  if code < 286261249 then
                    if code == 286261248 then (-131) else 0
                  else
                    if code == 286261249 then (923) else 0
          else
            if code < 536940544 then
              if code < 536871168 then
                if code < 287309824 then
                  if code < 286265344 then
                    if code == 286261504 then (884) else 0
                  else
                    if code == 286265344 then (235) else 0
                else
                  if code < 301989888 then
                    if code == 287309824 then (-450) else 0
                  else
                    if code == 301989888 then (603) else 0
              else
                if code < 536936448 then
                  if code < 536875008 then
                    if code == 536871168 then (-261) else 0
                  else
                    if code == 536875008 then (-39) else 0
                else
                  if code < 536936449 then
                    if code == 536936448 then (-359) else 0
                  else
                    if code == 536936449 then (-839) else 0
            else
              if code < 537985024 then
                if code < 537919488 then
                  if code < 537001984 then
                    if code == 536940544 then (-591) else 0
                  else
                    if code == 537001984 then (-1017) else 0
                else
                  if code < 537919489 then
                    if code == 537919488 then (-228) else 0
                  else
                    if code == 537919489 then (-789) else 0
              else
                if code < 4294967313 then
                  if code < 553648128 then
                    if code == 537985024 then (-653) else 0
                  else
                    if code == 553648128 then (-269) else 0
                else
                  if code < 4294967328 then
                    if code == 4294967313 then (-414) else 0
                  else
                    if code < 4294967568 then
                      if code == 4294967328 then (421) else 0
                    else
                      if code == 4294967568 then (-187) else 0
        else
          if code < 4311748608 then
            if code < 4296015888 then
              if code < 4294971648 then
                if code < 4294971393 then
                  if code < 4294967824 then
                    if code == 4294967808 then (-659) else 0
                  else
                    if code == 4294967824 then (321) else 0
                else
                  if code < 4294971408 then
                    if code == 4294971393 then (117) else 0
                  else
                    if code == 4294971408 then (74) else 0
              else
                if code < 4294975504 then
                  if code < 4294975488 then
                    if code == 4294971648 then (-375) else 0
                  else
                    if code == 4294975488 then (-247) else 0
                else
                  if code < 4295032848 then
                    if code == 4294975504 then (-548) else 0
                  else
                    if code == 4295032848 then (-516) else 0
            else
              if code < 4311744528 then
                if code < 4296019968 then
                  if code < 4296016128 then
                    if code == 4296015888 then (-317) else 0
                  else
                    if code == 4296016128 then (-532) else 0
                else
                  if code < 4296019984 then
                    if code == 4296019968 then (-473) else 0
                  else
                    if code == 4296019984 then (706) else 0
              else
                if code < 4311744544 then
                  if code < 4311744529 then
                    if code == 4311744528 then (330) else 0
                  else
                    if code == 4311744529 then (544) else 0
                else
                  if code < 4311744784 then
                    if code == 4311744544 then (-214) else 0
                  else
                    if code == 4311744784 then (-703) else 0
          else
            if code < 4563403008 then
              if code < 4312793344 then
                if code < 4311810048 then
                  if code < 4311748624 then
                    if code == 4311748608 then (-70) else 0
                  else
                    if code == 4311748624 then (923) else 0
                else
                  if code < 4312793088 then
                    if code == 4311810048 then (-507) else 0
                  else
                    if code == 4312793088 then (-344) else 0
              else
                if code < 4563402753 then
                  if code < 4328525824 then
                    if code == 4312793344 then (722) else 0
                  else
                    if code == 4328525824 then (934) else 0
                else
                  if code < 4563402768 then
                    if code == 4563402753 then (-496) else 0
                  else
                    if code == 4563402768 then (283) else 0
            else
              if code < 4564451328 then
                if code < 4563410944 then
                  if code < 4563407104 then
                    if code == 4563403008 then (-261) else 0
                  else
                    if code == 4563407104 then (593) else 0
                else
                  if code < 4563468288 then
                    if code == 4563410944 then (-657) else 0
                  else
                    if code == 4563468288 then (-626) else 0
              else
                if code < 4580179968 then
                  if code < 4564451344 then
                    if code == 4564451328 then (-481) else 0
                  else
                    if code == 4564451344 then (869) else 0
                else
                  if code < 4580179969 then
                    if code == 4580179968 then (3) else 0
                  else
                    if code < 4580180224 then
                      if code == 4580179969 then (-1015) else 0
                    else
                      if code == 4580180224 then (-812) else 0
  else
    if code < 281474976715264 then
      if code < 1099512676608 then
        if code < 68736253968 then
          if code < 68719546368 then
            if code < 68719480848 then
              if code < 68719476993 then
                if code < 68719476738 then
                  if code < 4831838464 then
                    if code == 4580184064 then (-821) else 0
                  else
                    if code == 4831838464 then (-1006) else 0
                else
                  if code < 68719476753 then
                    if code == 68719476738 then (-421) else 0
                  else
                    if code == 68719476753 then (414) else 0
              else
                if code < 68719477249 then
                  if code < 68719477248 then
                    if code == 68719476993 then (-74) else 0
                  else
                    if code == 68719477248 then (247) else 0
                else
                  if code < 68719480833 then
                    if code == 68719477249 then (548) else 0
                  else
                    if code == 68719480833 then (187) else 0
            else
              if code < 68719542273 then
                if code < 68719484928 then
                  if code < 68719481088 then
                    if code == 68719480848 then (117) else 0
                  else
                    if code == 68719481088 then (375) else 0
                else
                  if code < 68719484929 then
                    if code == 68719484928 then (659) else 0
                  else
                    if code == 68719484929 then (-321) else 0
              else
                if code < 68719542528 then
                  if code < 68719542288 then
                    if code == 68719542273 then (-313) else 0
                  else
                    if code == 68719542288 then (453) else 0
                else
                  if code < 68719542784 then
                    if code == 68719542528 then (-454) else 0
                  else
                    if code == 68719542784 then (599) else 0
          else
            if code < 68720525569 then
              if code < 68720525313 then
                if code < 68719607808 then
                  if code < 68719546624 then
                    if code == 68719546368 then (263) else 0
                  else
                    if code == 68719546624 then (-622) else 0
                else
                  if code < 68719611904 then
                    if code == 68719607808 then (375) else 0
                  else
                    if code == 68719611904 then (773) else 0
              else
                if code < 68720525329 then
                  if code < 68720525314 then
                    if code == 68720525313 then (-24) else 0
                  else
                    if code == 68720525314 then (367) else 0
                else
                  if code < 68720525568 then
                    if code == 68720525329 then (-391) else 0
                  else
                    if code == 68720525568 then (-306) else 0
            else
              if code < 68720590848 then
                if code < 68720529409 then
                  if code < 68720529408 then
                    if code == 68720525569 then (-821) else 0
                  else
                    if code == 68720529408 then (-72) else 0
                else
                  if code < 68720533504 then
                    if code == 68720529409 then (-724) else 0
                  else
                    if code == 68720533504 then (294) else 0
              else
                if code < 68720591104 then
                  if code < 68720590864 then
                    if code == 68720590848 then (129) else 0
                  else
                    if code == 68720590864 then (1048) else 0
                else
                  if code < 68721574144 then
                    if code == 68720591104 then (-943) else 0
                  else
                    if code == 68721574144 then (-627) else 0
        else
          if code < 73014448384 then
            if code < 68737302784 then
              if code < 68736319488 then
                if code < 68736254209 then
                  if code < 68736254208 then
                    if code == 68736253968 then (117) else 0
                  else
                    if code == 68736254208 then (575) else 0
                else
                  if code < 68736258048 then
                    if code == 68736254209 then (-553) else 0
                  else
                    if code == 68736258048 then (609) else 0
              else
                if code < 68736323584 then
                  if code < 68736319489 then
                    if code == 68736319488 then (547) else 0
                  else
                    if code == 68736319489 then (-787) else 0
                else
                  if code < 68737302528 then
                    if code == 68736323584 then (-436) else 0
                  else
                    if code == 68737302528 then (548) else 0
            else
              if code < 73014444033 then
                if code < 68987977728 then
                  if code < 68987912193 then
                    if code == 68737302784 then (-170) else 0
                  else
                    if code == 68987912193 then (497) else 0
                else
                  if code < 68988960768 then
                    if code == 68987977728 then (548) else 0
                  else
                    if code == 68988960768 then (569) else 0
              else
                if code < 73014444288 then
                  if code < 73014444048 then
                    if code == 73014444033 then (-560) else 0
                  else
                    if code == 73014444048 then (560) else 0
                else
                  if code < 73014448128 then
                    if code == 73014444288 then (-61) else 0
                  else
                    if code == 73014448128 then (61) else 0
          else
            if code < 1099511628288 then
              if code < 73282879488 then
                if code < 73015492608 then
                  if code < 73014509568 then
                    if code == 73014448384 then (793) else 0
                  else
                    if code == 73014509568 then (-477) else 0
                else
                  if code < 73031221248 then
                    if code == 73015492608 then (-275) else 0
                  else
                    if code == 73031221248 then (428) else 0
              else
                if code < 1099511627808 then
                  if code < 1099511627793 then
                    if code == 73282879488 then (458) else 0
                  else
                    if code == 1099511627793 then (-375) else 0
                else
                  if code < 1099511628048 then
                    if code == 1099511627808 then (476) else 0
                  else
                    if code == 1099511628048 then (-104) else 0
            else
              if code < 1099511635968 then
                if code < 1099511631888 then
                  if code < 1099511631873 then
                    if code == 1099511628288 then (-434) else 0
                  else
                    if code == 1099511631873 then (227) else 0
                else
                  if code < 1099511632128 then
                    if code == 1099511631888 then (617) else 0
                  else
                    if code == 1099511632128 then (-336) else 0
              else
                if code < 1099511693328 then
                  if code < 1099511635984 then
                    if code == 1099511635968 then (73) else 0
                  else
                    if code == 1099511635984 then (-585) else 0
                else
                  if code < 1099511697408 then
                    if code == 1099511693328 then (-292) else 0
                  else
                    if code < 1099512676368 then
                      if code == 1099511697408 then (-435) else 0
                    else
                      if code == 1099512676368 then (3) else 0
      else
        if code < 17592186114064 then
          if code < 17592186044673 then
            if code < 1099780063233 then
              if code < 1099528405248 then
                if code < 1099528404993 then
                  if code < 1099512680448 then
                    if code == 1099512676608 then (-532) else 0
                  else
                    if code == 1099512680448 then (-248) else 0
                else
                  if code < 1099528405024 then
                    if code == 1099528404993 then (-401) else 0
                  else
                    if code == 1099528405024 then (1) else 0
              else
                if code < 1099528409088 then
                  if code < 1099528405264 then
                    if code == 1099528405248 then (-159) else 0
                  else
                    if code == 1099528405264 then (-701) else 0
                else
                  if code < 1099528413184 then
                    if code == 1099528409088 then (130) else 0
                  else
                    if code == 1099528413184 then (-530) else 0
            else
              if code < 1099780071424 then
                if code < 1099780067328 then
                  if code < 1099780063248 then
                    if code == 1099780063233 then (-484) else 0
                  else
                    if code == 1099780063248 then (-66) else 0
                else
                  if code < 1099780067584 then
                    if code == 1099780067328 then (289) else 0
                  else
                    if code == 1099780067584 then (648) else 0
              else
                if code < 17592186044433 then
                  if code < 17592186044418 then
                    if code == 1099780071424 then (-749) else 0
                  else
                    if code == 17592186044418 then (-276) else 0
                else
                  if code < 17592186044448 then
                    if code == 17592186044433 then (163) else 0
                  else
                    if code == 17592186044448 then (360) else 0
          else
            if code < 17592186048768 then
              if code < 17592186045184 then
                if code < 17592186044928 then
                  if code < 17592186044704 then
                    if code == 17592186044673 then (-661) else 0
                  else
                    if code == 17592186044704 then (-424) else 0
                else
                  if code < 17592186044944 then
                    if code == 17592186044928 then (-227) else 0
                  else
                    if code == 17592186044944 then (561) else 0
              else
                if code < 17592186048528 then
                  if code < 17592186048513 then
                    if code == 17592186045184 then (266) else 0
                  else
                    if code == 17592186048513 then (-377) else 0
                else
                  if code < 17592186048544 then
                    if code == 17592186048528 then (-214) else 0
                  else
                    if code == 17592186048544 then (408) else 0
            else
              if code < 17592186052624 then
                if code < 17592186049024 then
                  if code < 17592186048784 then
                    if code == 17592186048768 then (-102) else 0
                  else
                    if code == 17592186048784 then (-499) else 0
                else
                  if code < 17592186052608 then
                    if code == 17592186049024 then (-129) else 0
                  else
                    if code == 17592186052608 then (471) else 0
              else
                if code < 17592186109953 then
                  if code < 17592186052864 then
                    if code == 17592186052624 then (876) else 0
                  else
                    if code == 17592186052864 then (-926) else 0
                else
                  if code < 17592186110208 then
                    if code == 17592186109953 then (-123) else 0
                  else
                    if code < 17592186114048 then
                      if code == 17592186110208 then (-578) else 0
                    else
                      if code == 17592186114048 then (505) else 0
        else
          if code < 17592454479888 then
            if code < 17592202821648 then
              if code < 17592187097104 then
                if code < 17592187093009 then
                  if code < 17592187092993 then
                    if code == 17592186114064 then (550) else 0
                  else
                    if code == 17592187092993 then (-534) else 0
                else
                  if code < 17592187093264 then
                    if code == 17592187093009 then (446) else 0
                  else
                    if code == 17592187093264 then (510) else 0
              else
                if code < 17592187101184 then
                  if code < 17592187097344 then
                    if code == 17592187097104 then (-657) else 0
                  else
                    if code == 17592187097344 then (651) else 0
                else
                  if code < 17592202821633 then
                    if code == 17592187101184 then (-707) else 0
                  else
                    if code == 17592202821633 then (220) else 0
            else
              if code < 17592202825744 then
                if code < 17592202821904 then
                  if code < 17592202821649 then
                    if code == 17592202821648 then (42) else 0
                  else
                    if code == 17592202821649 then (785) else 0
                else
                  if code < 17592202825729 then
                    if code == 17592202821904 then (-799) else 0
                  else
                    if code == 17592202825729 then (318) else 0
              else
                if code < 17592202829824 then
                  if code < 17592202825984 then
                    if code == 17592202825744 then (-191) else 0
                  else
                    if code == 17592202825984 then (887) else 0
                else
                  if code < 17592454479873 then
                    if code == 17592202829824 then (863) else 0
                  else
                    if code == 17592454479873 then (-14) else 0
          else
            if code < 281474976710913 then
              if code < 17592454484224 then
                if code < 17592454480384 then
                  if code < 17592454479889 then
                    if code == 17592454479888 then (-495) else 0
                  else
                    if code == 17592454479889 then (714) else 0
                else
                  if code < 17592454483984 then
                    if code == 17592454480384 then (397) else 0
                  else
                    if code == 17592454483984 then (81) else 0
              else
                if code < 281474976710658 then
                  if code < 17592454488064 then
                    if code == 17592454484224 then (-663) else 0
                  else
                    if code == 17592454488064 then (988) else 0
                else
                  if code < 281474976710688 then
                    if code == 281474976710658 then (-524) else 0
                  else
                    if code == 281474976710688 then (485) else 0
            else
              if code < 281474976711424 then
                if code < 281474976711168 then
                  if code < 281474976710928 then
                    if code == 281474976710913 then (-232) else 0
                  else
                    if code == 281474976710928 then (-391) else 0
                else
                  if code < 281474976711184 then
                    if code == 281474976711168 then (-232) else 0
                  else
                    if code == 281474976711184 then (642) else 0
              else
                if code < 281474976714769 then
                  if code < 281474976714768 then
                    if code == 281474976711424 then (1) else 0
                  else
                    if code == 281474976714768 then (74) else 0
                else
                  if code < 281474976715009 then
                    if code == 281474976714769 then (912) else 0
                  else
                    if code < 281474976715024 then
                      if code == 281474976715009 then (-134) else 0
                    else
                      if code == 281474976715024 then (-24) else 0
    else
      if code < 4503599644147969 then
        if code < 281475245150464 then
          if code < 281474977759504 then
            if code < 281474976776704 then
              if code < 281474976722944 then
                if code < 281474976718849 then
                  if code < 281474976718848 then
                    if code == 281474976715264 then (-716) else 0
                  else
                    if code == 281474976718848 then (74) else 0
                else
                  if code < 281474976719104 then
                    if code == 281474976718849 then (699) else 0
                  else
                    if code == 281474976719104 then (637) else 0
              else
                if code < 281474976776448 then
                  if code < 281474976776193 then
                    if code == 281474976722944 then (1073) else 0
                  else
                    if code == 281474976776193 then (-128) else 0
                else
                  if code < 281474976776464 then
                    if code == 281474976776448 then (-79) else 0
                  else
                    if code == 281474976776464 then (635) else 0
            else
              if code < 281474976784384 then
                if code < 281474976780304 then
                  if code < 281474976780289 then
                    if code == 281474976776704 then (340) else 0
                  else
                    if code == 281474976780289 then (770) else 0
                else
                  if code < 281474976780544 then
                    if code == 281474976780304 then (-502) else 0
                  else
                    if code == 281474976780544 then (-895) else 0
              else
                if code < 281474977759249 then
                  if code < 281474977759248 then
                    if code == 281474976784384 then (851) else 0
                  else
                    if code == 281474977759248 then (110) else 0
                else
                  if code < 281474977759489 then
                    if code == 281474977759249 then (508) else 0
                  else
                    if code == 281474977759489 then (-999) else 0
          else
            if code < 281474993488384 then
              if code < 281474993487873 then
                if code < 281474977763344 then
                  if code < 281474977759744 then
                    if code == 281474977759504 then (930) else 0
                  else
                    if code == 281474977759744 then (-1070) else 0
                else
                  if code < 281474977767424 then
                    if code == 281474977763344 then (899) else 0
                  else
                    if code == 281474977767424 then (-437) else 0
              else
                if code < 281474993487889 then
                  if code < 281474993487888 then
                    if code == 281474993487873 then (216) else 0
                  else
                    if code == 281474993487888 then (-365) else 0
                else
                  if code < 281474993488129 then
                    if code == 281474993487889 then (-434) else 0
                  else
                    if code == 281474993488129 then (-849) else 0
            else
              if code < 281475245146369 then
                if code < 281474993496064 then
                  if code < 281474993491969 then
                    if code == 281474993488384 then (511) else 0
                  else
                    if code == 281474993491969 then (728) else 0
                else
                  if code < 281475245146128 then
                    if code == 281474993496064 then (209) else 0
                  else
                    if code == 281475245146128 then (-205) else 0
              else
                if code < 281475245146624 then
                  if code < 281475245146384 then
                    if code == 281475245146369 then (394) else 0
                  else
                    if code == 281475245146384 then (1023) else 0
                else
                  if code < 281475245150208 then
                    if code == 281475245146624 then (872) else 0
                  else
                    if code == 281475245150208 then (-254) else 0
        else
          if code < 4503599627436049 then
            if code < 4503599627374608 then
              if code < 4503599627370754 then
                if code < 4503599627370528 then
                  if code < 4503599627370498 then
                    if code == 281475245150464 then (823) else 0
                  else
                    if code == 4503599627370498 then (-345) else 0
                else
                  if code < 4503599627370753 then
                    if code == 4503599627370528 then (320) else 0
                  else
                    if code == 4503599627370753 then (-130) else 0
              else
                if code < 4503599627371009 then
                  if code < 4503599627370768 then
                    if code == 4503599627370754 then (-752) else 0
                  else
                    if code == 4503599627370768 then (262) else 0
                else
                  if code < 4503599627371264 then
                    if code == 4503599627371009 then (-861) else 0
                  else
                    if code == 4503599627371264 then (415) else 0
            else
              if code < 4503599627375104 then
                if code < 4503599627374849 then
                  if code < 4503599627374848 then
                    if code == 4503599627374608 then (320) else 0
                  else
                    if code == 4503599627374848 then (-104) else 0
                else
                  if code < 4503599627374864 then
                    if code == 4503599627374849 then (327) else 0
                  else
                    if code == 4503599627374864 then (-475) else 0
              else
                if code < 4503599627378689 then
                  if code < 4503599627378688 then
                    if code == 4503599627375104 then (805) else 0
                  else
                    if code == 4503599627378688 then (271) else 0
                else
                  if code < 4503599627378944 then
                    if code == 4503599627378689 then (-539) else 0
                  else
                    if code == 4503599627378944 then (173) else 0
          else
            if code < 4503599628419073 then
              if code < 4503599627440129 then
                if code < 4503599627436304 then
                  if code < 4503599627436289 then
                    if code == 4503599627436049 then (716) else 0
                  else
                    if code == 4503599627436289 then (-600) else 0
                else
                  if code < 4503599627436544 then
                    if code == 4503599627436304 then (780) else 0
                  else
                    if code == 4503599627436544 then (-1022) else 0
              else
                if code < 4503599627440384 then
                  if code < 4503599627440144 then
                    if code == 4503599627440129 then (233) else 0
                  else
                    if code == 4503599627440144 then (-233) else 0
                else
                  if code < 4503599627444224 then
                    if code == 4503599627440384 then (404) else 0
                  else
                    if code == 4503599627444224 then (-404) else 0
            else
              if code < 4503599628423168 then
                if code < 4503599628419344 then
                  if code < 4503599628419088 then
                    if code == 4503599628419073 then (-79) else 0
                  else
                    if code == 4503599628419088 then (131) else 0
                else
                  if code < 4503599628419584 then
                    if code == 4503599628419344 then (33) else 0
                  else
                    if code == 4503599628419584 then (-687) else 0
              else
                if code < 4503599628423424 then
                  if code < 4503599628423169 then
                    if code == 4503599628423168 then (131) else 0
                  else
                    if code == 4503599628423169 then (688) else 0
                else
                  if code < 4503599628427264 then
                    if code == 4503599628423424 then (-664) else 0
                  else
                    if code < 4503599644147728 then
                      if code == 4503599628427264 then (1033) else 0
                    else
                      if code == 4503599644147728 then (525) else 0
      else
        if code < 72057594306363648 then
          if code < 72057594037993473 then
            if code < 72057594037927953 then
              if code < 4503599895806209 then
                if code < 4503599644151809 then
                  if code < 4503599644148224 then
                    if code == 4503599644147969 then (638) else 0
                  else
                    if code == 4503599644148224 then (-291) else 0
                else
                  if code < 4503599644152064 then
                    if code == 4503599644151809 then (-335) else 0
                  else
                    if code == 4503599644152064 then (-476) else 0
              else
                if code < 4503599895810048 then
                  if code < 4503599895806464 then
                    if code == 4503599895806209 then (-615) else 0
                  else
                    if code == 4503599895806464 then (-756) else 0
                else
                  if code < 72057594037927938 then
                    if code == 4503599895810048 then (444) else 0
                  else
                    if code == 72057594037927938 then (-421) else 0
            else
              if code < 72057594037932048 then
                if code < 72057594037928448 then
                  if code < 72057594037928193 then
                    if code == 72057594037927953 then (542) else 0
                  else
                    if code == 72057594037928193 then (-116) else 0
                else
                  if code < 72057594037928449 then
                    if code == 72057594037928448 then (-76) else 0
                  else
                    if code == 72057594037928449 then (837) else 0
              else
                if code < 72057594037932289 then
                  if code < 72057594037932288 then
                    if code == 72057594037932048 then (117) else 0
                  else
                    if code == 72057594037932288 then (-165) else 0
                else
                  if code < 72057594037936128 then
                    if code == 72057594037932289 then (774) else 0
                  else
                    if code == 72057594037936128 then (601) else 0
          else
            if code < 72057594038977024 then
              if code < 72057594038976513 then
                if code < 72057594037993984 then
                  if code < 72057594037993488 then
                    if code == 72057594037993473 then (-313) else 0
                  else
                    if code == 72057594037993488 then (593) else 0
                else
                  if code < 72057594037997824 then
                    if code == 72057594037993984 then (875) else 0
                  else
                    if code == 72057594037997824 then (-622) else 0
              else
                if code < 72057594038976528 then
                  if code < 72057594038976514 then
                    if code == 72057594038976513 then (24) else 0
                  else
                    if code == 72057594038976514 then (783) else 0
                else
                  if code < 72057594038976768 then
                    if code == 72057594038976528 then (602) else 0
                  else
                    if code == 72057594038976768 then (-289) else 0
            else
              if code < 72057594054705168 then
                if code < 72057594038980609 then
                  if code < 72057594038980608 then
                    if code == 72057594038977024 then (-915) else 0
                  else
                    if code == 72057594038980608 then (-329) else 0
                else
                  if code < 72057594038984704 then
                    if code == 72057594038980609 then (-704) else 0
                  else
                    if code == 72057594038984704 then (294) else 0
              else
                if code < 72057594054705664 then
                  if code < 72057594054705408 then
                    if code == 72057594054705168 then (117) else 0
                  else
                    if code == 72057594054705408 then (518) else 0
                else
                  if code < 72057594054709248 then
                    if code == 72057594054705664 then (-694) else 0
                  else
                    if code < 72057594306363393 then
                      if code == 72057594054709248 then (117) else 0
                    else
                      if code == 72057594306363393 then (439) else 0
        else
          if code < 1152921504606859264 then
            if code < 1152921504606847489 then
              if code < 1152921504606847233 then
                if code < 1152921504606846994 then
                  if code < 1152921504606846993 then
                    if code == 72057594306363648 then (546) else 0
                  else
                    if code == 1152921504606846993 then (305) else 0
                else
                  if code < 1152921504606847008 then
                    if code == 1152921504606846994 then (386) else 0
                  else
                    if code == 1152921504606847008 then (648) else 0
              else
                if code < 1152921504606847249 then
                  if code < 1152921504606847248 then
                    if code == 1152921504606847233 then (458) else 0
                  else
                    if code == 1152921504606847248 then (23) else 0
                else
                  if code < 1152921504606847488 then
                    if code == 1152921504606847249 then (480) else 0
                  else
                    if code == 1152921504606847488 then (477) else 0
            else
              if code < 1152921504606851344 then
                if code < 1152921504606847744 then
                  if code < 1152921504606847504 then
                    if code == 1152921504606847489 then (-976) else 0
                  else
                    if code == 1152921504606847504 then (719) else 0
                else
                  if code < 1152921504606851073 then
                    if code == 1152921504606847744 then (-116) else 0
                  else
                    if code == 1152921504606851073 then (453) else 0
              else
                if code < 1152921504606855184 then
                  if code < 1152921504606855169 then
                    if code == 1152921504606851344 then (880) else 0
                  else
                    if code == 1152921504606855169 then (582) else 0
                else
                  if code < 1152921504606855424 then
                    if code == 1152921504606855184 then (623) else 0
                  else
                    if code == 1152921504606855424 then (-392) else 0
          else
            if code < 18446744073709552144 then
              if code < 18446744073709551888 then
                if code < 18446744073709551633 then
                  if code < 18446744073709551618 then
                    if code == 1152921504606859264 then (995) else 0
                  else
                    if code == 18446744073709551618 then (-693) else 0
                else
                  if code < 18446744073709551873 then
                    if code == 18446744073709551633 then (-379) else 0
                  else
                    if code == 18446744073709551873 then (89) else 0
              else
                if code < 18446744073709552128 then
                  if code < 18446744073709551889 then
                    if code == 18446744073709551888 then (-520) else 0
                  else
                    if code == 18446744073709551889 then (673) else 0
                else
                  if code < 18446744073709552129 then
                    if code == 18446744073709552128 then (89) else 0
                  else
                    if code == 18446744073709552129 then (-533) else 0
            else
              if code < 18446744073709555969 then
                if code < 18446744073709555713 then
                  if code < 18446744073709552384 then
                    if code == 18446744073709552144 then (-717) else 0
                  else
                    if code == 18446744073709552384 then (-1062) else 0
                else
                  if code < 18446744073709555729 then
                    if code == 18446744073709555713 then (66) else 0
                  else
                    if code == 18446744073709555729 then (-547) else 0
              else
                if code < 18446744073709559809 then
                  if code < 18446744073709556224 then
                    if code == 18446744073709555969 then (-925) else 0
                  else
                    if code == 18446744073709556224 then (437) else 0
                else
                  if code < 18446744073709559824 then
                    if code == 18446744073709559809 then (835) else 0
                  else
                    if code < 18446744073709563904 then
                      if code == 18446744073709559824 then (-770) else 0
                    else
                      if code == 18446744073709563904 then (979) else 0

def width (side : Bool) (k : ℕ) : ℕ :=
  let ab := shapes.getD k (0,0)
  if side then ab.2 else ab.1

def isAnchor (k : ℕ) : ℕ := if k < 2 then 1 else 0
def costs : List ℕ := [0, 0, 0, 0, 2, 2, 2, 2, 3, 3, 6, 6, 6, 6, 6, 7, 7]
def cost (k : ℕ) : ℕ := costs.getD k 0

def tally (f : ℕ → ℕ) (xs : List ℕ) : ℕ := (xs.map f).sum
def widths (side : Bool) : List ℕ → ℕ := tally (width side)

def base (side : Bool) : ℤ := coeffs.getD (if side then 18 else 0) 0
def payment (side : Bool) (k : ℕ) : ℤ := coeffs.getD ((if side then 19 else 1) + k) 0
def slotBudget : ℤ := coeffs.getD 36 0
def anchorBudget : ℤ := coeffs.getD 37 0
def costBudget : ℤ := coeffs.getD 38 0

def charge (xs : List ℕ) : ℤ :=
  let code := (xs.map (fun k => (16 : ℕ)^k)).sum
  chargeCode code

def signedCharge (side : Bool) (xs : List ℕ) : ℤ :=
  if side then charge xs else -charge xs

def minCharge (side : Bool) (p : List ℕ) (r : ℕ) : ℤ :=
  if r ≤ 1 then 0 else
    ((p.sublists.filter (fun q => decide (q.length = r+1 ∧ widths (!side) q ≤ 33))).map
      (signedCharge side)).foldr min 100000

def enumProfile (side : Bool) : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | n + 1, lo, cap =>
      [] :: (List.range' lo (17-lo)).flatMap (fun k =>
        if width side k ≤ cap then (enumProfile side n k (cap-width side k)).map (List.cons k)
        else [])

def parts : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, e, _ => if e = 0 then [[]] else []
  | n+1, e, lo => if e = 0 then [[]] else
      (List.range' lo (e+1-lo)).flatMap (fun k => (parts n (e-k) k).map (List.cons k))

def profileOK (side : Bool) (p : List ℕ) : Bool :=
  let s := widths side p
  if 20 ≤ s ∧ tally isAnchor p ≤ 6 ∧ tally cost p ≤ 8 then
    let e := s-20
    (parts e e 1).all (fun qs =>
      scoreOK e (tally (fun r => r*r) qs)
        (base side + (p.map (payment side)).sum + (qs.map (minCharge side p)).sum))
  else true

def checkFrom (side : Bool) (pre : List ℕ) (m lo cap : ℕ) : Bool :=
  ((enumProfile side m lo cap).map (fun t => pre ++ t)).all (profileOK side)

theorem checkFrom_split (side : Bool) (pre : List ℕ) (m lo cap : ℕ)
    (h0 : profileOK side pre = true)
    (h : ∀ k, lo ≤ k → k < 17 → width side k ≤ cap →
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
theorem chk8 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) 6 0 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk9 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) 6 2 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk10 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) 6 3 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk12 : checkFrom false (((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [4]) 5 4 ((((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk13 : checkFrom false (((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [5]) 5 5 ((((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk14 : checkFrom false (((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [8]) 5 8 ((((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk15 : checkFrom false (((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [10]) 5 10 ((((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk16 : checkFrom false (((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [11]) 5 11 ((((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk17 : checkFrom false (((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [15]) 5 15 ((((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk11 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) 6 4 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) = true :=
  checkFrom_split false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) 5 4 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk12
      · exact chk13
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact chk14
      · exact absurd h3 (by decide)
      · exact chk15
      · exact chk16
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact chk17
      · exact absurd h3 (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk18 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) 6 5 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk19 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [6]) 6 6 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk20 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [8]) 6 8 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk21 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [10]) 6 10 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk22 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [11]) 6 11 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk23 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [12]) 6 12 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk24 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [13]) 6 13 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk25 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [15]) 6 15 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk26 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [16]) 6 16 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk7 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) 7 0 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) = true :=
  checkFrom_split false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) 6 0 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk8
      · exact absurd h3 (by decide)
      · exact chk9
      · exact chk10
      · exact chk11
      · exact chk18
      · exact chk19
      · exact absurd h3 (by decide)
      · exact chk20
      · exact absurd h3 (by decide)
      · exact chk21
      · exact chk22
      · exact chk23
      · exact chk24
      · exact absurd h3 (by decide)
      · exact chk25
      · exact chk26
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk27 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [1]) 7 1 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk29 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [2]) 6 2 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk30 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [3]) 6 3 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk31 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) 6 4 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk32 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [5]) 6 5 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk33 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [8]) 6 8 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk34 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [10]) 6 10 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk35 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [11]) 6 11 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk36 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [12]) 6 12 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk37 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [15]) 6 15 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk38 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [16]) 6 16 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk28 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) 7 2 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) = true :=
  checkFrom_split false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) 6 2 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk29
      · exact chk30
      · exact chk31
      · exact chk32
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact chk33
      · exact absurd h3 (by decide)
      · exact chk34
      · exact chk35
      · exact chk36
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact chk37
      · exact chk38
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk40 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [4]) 6 4 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk41 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [5]) 6 5 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk42 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [8]) 6 8 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk43 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [10]) 6 10 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk44 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [11]) 6 11 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk45 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [12]) 6 12 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk46 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [15]) 6 15 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk39 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) 7 3 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) = true :=
  checkFrom_split false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) 6 3 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd h3 (by decide)
      · exact chk40
      · exact chk41
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact chk42
      · exact absurd h3 (by decide)
      · exact chk43
      · exact chk44
      · exact chk45
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact chk46
      · exact absurd h3 (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk48 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [4]) 6 4 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk49 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [5]) 6 5 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk50 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [6]) 6 6 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk51 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [8]) 6 8 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk52 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [10]) 6 10 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk53 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [11]) 6 11 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk54 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [12]) 6 12 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk55 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [13]) 6 13 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk56 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [15]) 6 15 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk57 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [16]) 6 16 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk47 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) 7 4 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) = true :=
  checkFrom_split false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) 6 4 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk48
      · exact chk49
      · exact chk50
      · exact absurd h3 (by decide)
      · exact chk51
      · exact absurd h3 (by decide)
      · exact chk52
      · exact chk53
      · exact chk54
      · exact chk55
      · exact absurd h3 (by decide)
      · exact chk56
      · exact chk57
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk59 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) ++ [5]) 6 5 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk60 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) ++ [6]) 6 6 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk61 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) ++ [8]) 6 8 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk62 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) ++ [10]) 6 10 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk63 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) ++ [11]) 6 11 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk64 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) ++ [12]) 6 12 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk65 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) ++ [15]) 6 15 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk66 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) ++ [16]) 6 16 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk58 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) 7 5 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) = true :=
  checkFrom_split false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) 6 5 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk59
      · exact chk60
      · exact absurd h3 (by decide)
      · exact chk61
      · exact absurd h3 (by decide)
      · exact chk62
      · exact chk63
      · exact chk64
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact chk65
      · exact chk66
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk67 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [6]) 7 6 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk68 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [7]) 7 7 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk69 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [8]) 7 8 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk70 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [9]) 7 9 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk71 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [10]) 7 10 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk72 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [11]) 7 11 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk73 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [12]) 7 12 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk74 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [13]) 7 13 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk75 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [14]) 7 14 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk76 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [15]) 7 15 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk77 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [16]) 7 16 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk6 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) 8 0 (((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) 7 0 (((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk7
      · exact chk27
      · exact chk28
      · exact chk39
      · exact chk47
      · exact chk58
      · exact chk67
      · exact chk68
      · exact chk69
      · exact chk70
      · exact chk71
      · exact chk72
      · exact chk73
      · exact chk74
      · exact chk75
      · exact chk76
      · exact chk77
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk78 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [1]) 8 1 (((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk80 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [2]) 7 2 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk81 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [3]) 7 3 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk83 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [4]) 6 4 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk84 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [5]) 6 5 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk85 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [8]) 6 8 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk86 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [10]) 6 10 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk87 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [11]) 6 11 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk88 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [12]) 6 12 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk89 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [15]) 6 15 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk90 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [16]) 6 16 (((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk82 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) 7 4 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) = true :=
  checkFrom_split false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) 6 4 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk83
      · exact chk84
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact chk85
      · exact absurd h3 (by decide)
      · exact chk86
      · exact chk87
      · exact chk88
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact chk89
      · exact chk90
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk91 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [5]) 7 5 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk92 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [6]) 7 6 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk93 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [7]) 7 7 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk94 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [8]) 7 8 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk95 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [10]) 7 10 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk96 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [11]) 7 11 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk97 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [12]) 7 12 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk98 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [13]) 7 13 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk99 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [15]) 7 15 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk100 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [16]) 7 16 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk79 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) 8 2 (((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) 7 2 (((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk80
      · exact chk81
      · exact chk82
      · exact chk91
      · exact chk92
      · exact chk93
      · exact chk94
      · exact absurd h3 (by decide)
      · exact chk95
      · exact chk96
      · exact chk97
      · exact chk98
      · exact absurd h3 (by decide)
      · exact chk99
      · exact chk100
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk102 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [3]) 7 3 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk103 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [4]) 7 4 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk104 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [5]) 7 5 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk105 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [6]) 7 6 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk106 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [7]) 7 7 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk107 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [8]) 7 8 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk108 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [10]) 7 10 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk109 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [11]) 7 11 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk110 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [12]) 7 12 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk111 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [13]) 7 13 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk112 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [15]) 7 15 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk113 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [16]) 7 16 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk101 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) 8 3 (((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) 7 3 (((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk102
      · exact chk103
      · exact chk104
      · exact chk105
      · exact chk106
      · exact chk107
      · exact absurd h3 (by decide)
      · exact chk108
      · exact chk109
      · exact chk110
      · exact chk111
      · exact absurd h3 (by decide)
      · exact chk112
      · exact chk113
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk115 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [4]) 7 4 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk116 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [5]) 7 5 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk117 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [6]) 7 6 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk118 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [7]) 7 7 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk119 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [8]) 7 8 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk120 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [9]) 7 9 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk121 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [10]) 7 10 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk122 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [11]) 7 11 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk123 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [12]) 7 12 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk124 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [13]) 7 13 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk125 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [14]) 7 14 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk126 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [15]) 7 15 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk127 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [16]) 7 16 ((((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk114 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) 8 4 (((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) 7 4 (((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk115
      · exact chk116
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
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk128 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) 8 5 (((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk129 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [6]) 8 6 (((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk130 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [7]) 8 7 (((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk131 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [8]) 8 8 (((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk132 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [9]) 8 9 (((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk133 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [10]) 8 10 (((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk134 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [11]) 8 11 (((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk135 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [12]) 8 12 (((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk136 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [13]) 8 13 (((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk137 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [14]) 8 14 (((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk138 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [15]) 8 15 (((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk139 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [16]) 8 16 (((((33 - width false 0) - width false 0) - width false 0) - width false 0) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk5 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) 9 0 ((((33 - width false 0) - width false 0) - width false 0) - width false 0) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) 8 0 ((((33 - width false 0) - width false 0) - width false 0) - width false 0) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk6
      · exact chk78
      · exact chk79
      · exact chk101
      · exact chk114
      · exact chk128
      · exact chk129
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
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk141 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [1]) ++ [2]) 8 2 (((((33 - width false 0) - width false 0) - width false 0) - width false 1) - width false 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk142 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [1]) ++ [3]) 8 3 (((((33 - width false 0) - width false 0) - width false 0) - width false 1) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk143 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [1]) ++ [4]) 8 4 (((((33 - width false 0) - width false 0) - width false 0) - width false 1) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk144 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [1]) ++ [5]) 8 5 (((((33 - width false 0) - width false 0) - width false 0) - width false 1) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk145 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [1]) ++ [6]) 8 6 (((((33 - width false 0) - width false 0) - width false 0) - width false 1) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk146 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [1]) ++ [7]) 8 7 (((((33 - width false 0) - width false 0) - width false 0) - width false 1) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk147 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [1]) ++ [8]) 8 8 (((((33 - width false 0) - width false 0) - width false 0) - width false 1) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk148 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [1]) ++ [10]) 8 10 (((((33 - width false 0) - width false 0) - width false 0) - width false 1) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk149 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [1]) ++ [11]) 8 11 (((((33 - width false 0) - width false 0) - width false 0) - width false 1) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk150 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [1]) ++ [12]) 8 12 (((((33 - width false 0) - width false 0) - width false 0) - width false 1) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk151 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [1]) ++ [13]) 8 13 (((((33 - width false 0) - width false 0) - width false 0) - width false 1) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk152 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [1]) ++ [15]) 8 15 (((((33 - width false 0) - width false 0) - width false 0) - width false 1) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk153 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [1]) ++ [16]) 8 16 (((((33 - width false 0) - width false 0) - width false 0) - width false 1) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk140 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [1]) 9 1 ((((33 - width false 0) - width false 0) - width false 0) - width false 1) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [1]) 8 1 ((((33 - width false 0) - width false 0) - width false 0) - width false 1) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd h3 (by decide)
      · exact chk141
      · exact chk142
      · exact chk143
      · exact chk144
      · exact chk145
      · exact chk146
      · exact chk147
      · exact absurd h3 (by decide)
      · exact chk148
      · exact chk149
      · exact chk150
      · exact chk151
      · exact absurd h3 (by decide)
      · exact chk152
      · exact chk153
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk156 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [2]) 7 2 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 2) - width false 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk157 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [3]) 7 3 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 2) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk158 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [4]) 7 4 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 2) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk159 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [5]) 7 5 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 2) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk160 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [6]) 7 6 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 2) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk161 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [8]) 7 8 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 2) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk162 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [10]) 7 10 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 2) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk163 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [11]) 7 11 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 2) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk164 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [12]) 7 12 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 2) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk165 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [13]) 7 13 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 2) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk166 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [15]) 7 15 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 2) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk167 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [16]) 7 16 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 2) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk155 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [2]) 8 2 (((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 2) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [2]) 7 2 (((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk156
      · exact chk157
      · exact chk158
      · exact chk159
      · exact chk160
      · exact absurd h3 (by decide)
      · exact chk161
      · exact absurd h3 (by decide)
      · exact chk162
      · exact chk163
      · exact chk164
      · exact chk165
      · exact absurd h3 (by decide)
      · exact chk166
      · exact chk167
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk169 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [3]) 7 3 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 3) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk170 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [4]) 7 4 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 3) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk171 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [5]) 7 5 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 3) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk172 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [6]) 7 6 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 3) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk173 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [8]) 7 8 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 3) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk174 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [10]) 7 10 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 3) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk175 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [11]) 7 11 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 3) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk176 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [12]) 7 12 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 3) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk177 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [15]) 7 15 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 3) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk178 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [16]) 7 16 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 3) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk168 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [3]) 8 3 (((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 3) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [3]) 7 3 (((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk169
      · exact chk170
      · exact chk171
      · exact chk172
      · exact absurd h3 (by decide)
      · exact chk173
      · exact absurd h3 (by decide)
      · exact chk174
      · exact chk175
      · exact chk176
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact chk177
      · exact chk178
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk180 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [4]) 7 4 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk181 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [5]) 7 5 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk182 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [6]) 7 6 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk183 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [7]) 7 7 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk184 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [8]) 7 8 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk185 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [10]) 7 10 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk186 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [11]) 7 11 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk187 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [12]) 7 12 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk188 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [13]) 7 13 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk189 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [15]) 7 15 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk190 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [16]) 7 16 ((((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk179 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) 8 4 (((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) 7 4 (((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk180
      · exact chk181
      · exact chk182
      · exact chk183
      · exact chk184
      · exact absurd h3 (by decide)
      · exact chk185
      · exact chk186
      · exact chk187
      · exact chk188
      · exact absurd h3 (by decide)
      · exact chk189
      · exact chk190
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk191 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [5]) 8 5 (((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk192 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [6]) 8 6 (((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk193 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [7]) 8 7 (((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk194 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [8]) 8 8 (((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk195 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [9]) 8 9 (((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk196 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [10]) 8 10 (((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk197 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [11]) 8 11 (((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk198 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [12]) 8 12 (((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk199 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [13]) 8 13 (((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk200 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [14]) 8 14 (((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk201 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [15]) 8 15 (((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk202 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [16]) 8 16 (((((33 - width false 0) - width false 0) - width false 0) - width false 2) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk154 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) 9 2 ((((33 - width false 0) - width false 0) - width false 0) - width false 2) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) 8 2 ((((33 - width false 0) - width false 0) - width false 0) - width false 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk155
      · exact chk168
      · exact chk179
      · exact chk191
      · exact chk192
      · exact chk193
      · exact chk194
      · exact chk195
      · exact chk196
      · exact chk197
      · exact chk198
      · exact chk199
      · exact chk200
      · exact chk201
      · exact chk202
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk205 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [3]) 7 3 ((((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 3) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk206 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [4]) 7 4 ((((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 3) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk207 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [5]) 7 5 ((((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 3) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk208 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [8]) 7 8 ((((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 3) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk209 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [10]) 7 10 ((((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 3) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk210 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [11]) 7 11 ((((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 3) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk211 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [12]) 7 12 ((((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 3) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk212 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [15]) 7 15 ((((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 3) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk213 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [16]) 7 16 ((((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 3) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk204 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [3]) 8 3 (((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 3) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [3]) 7 3 (((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk205
      · exact chk206
      · exact chk207
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact chk208
      · exact absurd h3 (by decide)
      · exact chk209
      · exact chk210
      · exact chk211
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact chk212
      · exact chk213
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk215 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [4]) ++ [4]) 7 4 ((((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 4) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk216 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [4]) ++ [5]) 7 5 ((((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 4) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk217 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [4]) ++ [6]) 7 6 ((((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 4) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk218 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [4]) ++ [7]) 7 7 ((((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 4) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk219 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [4]) ++ [8]) 7 8 ((((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 4) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk220 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [4]) ++ [10]) 7 10 ((((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 4) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk221 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [4]) ++ [11]) 7 11 ((((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 4) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk222 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [4]) ++ [12]) 7 12 ((((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 4) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk223 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [4]) ++ [13]) 7 13 ((((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 4) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk224 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [4]) ++ [15]) 7 15 ((((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 4) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk225 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [4]) ++ [16]) 7 16 ((((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 4) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk214 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [4]) 8 4 (((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 4) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [4]) 7 4 (((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 4) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk215
      · exact chk216
      · exact chk217
      · exact chk218
      · exact chk219
      · exact absurd h3 (by decide)
      · exact chk220
      · exact chk221
      · exact chk222
      · exact chk223
      · exact absurd h3 (by decide)
      · exact chk224
      · exact chk225
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk226 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [5]) 8 5 (((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk227 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [6]) 8 6 (((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk228 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [7]) 8 7 (((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk229 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [8]) 8 8 (((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk230 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [9]) 8 9 (((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk231 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [10]) 8 10 (((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk232 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [11]) 8 11 (((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk233 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [12]) 8 12 (((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk234 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [13]) 8 13 (((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk235 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [14]) 8 14 (((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk236 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [15]) 8 15 (((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk237 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [16]) 8 16 (((((33 - width false 0) - width false 0) - width false 0) - width false 3) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk203 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) 9 3 ((((33 - width false 0) - width false 0) - width false 0) - width false 3) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) 8 3 ((((33 - width false 0) - width false 0) - width false 0) - width false 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk204
      · exact chk214
      · exact chk226
      · exact chk227
      · exact chk228
      · exact chk229
      · exact chk230
      · exact chk231
      · exact chk232
      · exact chk233
      · exact chk234
      · exact chk235
      · exact chk236
      · exact chk237
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk239 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [4]) 8 4 (((((33 - width false 0) - width false 0) - width false 0) - width false 4) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk240 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [5]) 8 5 (((((33 - width false 0) - width false 0) - width false 0) - width false 4) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk241 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [6]) 8 6 (((((33 - width false 0) - width false 0) - width false 0) - width false 4) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk242 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [7]) 8 7 (((((33 - width false 0) - width false 0) - width false 0) - width false 4) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk243 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [8]) 8 8 (((((33 - width false 0) - width false 0) - width false 0) - width false 4) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk244 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [9]) 8 9 (((((33 - width false 0) - width false 0) - width false 0) - width false 4) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk245 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [10]) 8 10 (((((33 - width false 0) - width false 0) - width false 0) - width false 4) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk246 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [11]) 8 11 (((((33 - width false 0) - width false 0) - width false 0) - width false 4) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk247 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [12]) 8 12 (((((33 - width false 0) - width false 0) - width false 0) - width false 4) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk248 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [13]) 8 13 (((((33 - width false 0) - width false 0) - width false 0) - width false 4) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk249 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [14]) 8 14 (((((33 - width false 0) - width false 0) - width false 0) - width false 4) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk250 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [15]) 8 15 (((((33 - width false 0) - width false 0) - width false 0) - width false 4) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk251 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [16]) 8 16 (((((33 - width false 0) - width false 0) - width false 0) - width false 4) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk238 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) 9 4 ((((33 - width false 0) - width false 0) - width false 0) - width false 4) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) 8 4 ((((33 - width false 0) - width false 0) - width false 0) - width false 4) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk239
      · exact chk240
      · exact chk241
      · exact chk242
      · exact chk243
      · exact chk244
      · exact chk245
      · exact chk246
      · exact chk247
      · exact chk248
      · exact chk249
      · exact chk250
      · exact chk251
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk252 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [5]) 9 5 ((((33 - width false 0) - width false 0) - width false 0) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk253 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [6]) 9 6 ((((33 - width false 0) - width false 0) - width false 0) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk254 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [7]) 9 7 ((((33 - width false 0) - width false 0) - width false 0) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk255 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [8]) 9 8 ((((33 - width false 0) - width false 0) - width false 0) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk256 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [9]) 9 9 ((((33 - width false 0) - width false 0) - width false 0) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk257 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [10]) 9 10 ((((33 - width false 0) - width false 0) - width false 0) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk258 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [11]) 9 11 ((((33 - width false 0) - width false 0) - width false 0) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk259 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [12]) 9 12 ((((33 - width false 0) - width false 0) - width false 0) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk260 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [13]) 9 13 ((((33 - width false 0) - width false 0) - width false 0) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk261 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [14]) 9 14 ((((33 - width false 0) - width false 0) - width false 0) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk262 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [15]) 9 15 ((((33 - width false 0) - width false 0) - width false 0) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk263 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [16]) 9 16 ((((33 - width false 0) - width false 0) - width false 0) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk4 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [0]) 10 0 (((33 - width false 0) - width false 0) - width false 0) = true :=
  checkFrom_split false ((([] ++ [0]) ++ [0]) ++ [0]) 9 0 (((33 - width false 0) - width false 0) - width false 0) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk5
      · exact chk140
      · exact chk154
      · exact chk203
      · exact chk238
      · exact chk252
      · exact chk253
      · exact chk254
      · exact chk255
      · exact chk256
      · exact chk257
      · exact chk258
      · exact chk259
      · exact chk260
      · exact chk261
      · exact chk262
      · exact chk263
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk265 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [1]) 9 1 ((((33 - width false 0) - width false 0) - width false 1) - width false 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk266 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [2]) 9 2 ((((33 - width false 0) - width false 0) - width false 1) - width false 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk267 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [3]) 9 3 ((((33 - width false 0) - width false 0) - width false 1) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk268 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [4]) 9 4 ((((33 - width false 0) - width false 0) - width false 1) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk269 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [5]) 9 5 ((((33 - width false 0) - width false 0) - width false 1) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk270 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [6]) 9 6 ((((33 - width false 0) - width false 0) - width false 1) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk271 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [7]) 9 7 ((((33 - width false 0) - width false 0) - width false 1) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk272 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [8]) 9 8 ((((33 - width false 0) - width false 0) - width false 1) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk273 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [9]) 9 9 ((((33 - width false 0) - width false 0) - width false 1) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk274 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [10]) 9 10 ((((33 - width false 0) - width false 0) - width false 1) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk275 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [11]) 9 11 ((((33 - width false 0) - width false 0) - width false 1) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk276 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [12]) 9 12 ((((33 - width false 0) - width false 0) - width false 1) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk277 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [13]) 9 13 ((((33 - width false 0) - width false 0) - width false 1) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk278 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [14]) 9 14 ((((33 - width false 0) - width false 0) - width false 1) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk279 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [15]) 9 15 ((((33 - width false 0) - width false 0) - width false 1) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk280 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [16]) 9 16 ((((33 - width false 0) - width false 0) - width false 1) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk264 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [1]) 10 1 (((33 - width false 0) - width false 0) - width false 1) = true :=
  checkFrom_split false ((([] ++ [0]) ++ [0]) ++ [1]) 9 1 (((33 - width false 0) - width false 0) - width false 1) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · exact chk275
      · exact chk276
      · exact chk277
      · exact chk278
      · exact chk279
      · exact chk280
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk284 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [2]) ++ [2]) 7 2 ((((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 2) - width false 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk285 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [2]) ++ [3]) 7 3 ((((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 2) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk286 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [2]) ++ [4]) 7 4 ((((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 2) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk287 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [2]) ++ [5]) 7 5 ((((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 2) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk288 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [2]) ++ [8]) 7 8 ((((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 2) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk289 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [2]) ++ [10]) 7 10 ((((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 2) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk290 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [2]) ++ [11]) 7 11 ((((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 2) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk291 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [2]) ++ [12]) 7 12 ((((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 2) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk292 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [2]) ++ [15]) 7 15 ((((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 2) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk293 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [2]) ++ [16]) 7 16 ((((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 2) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk283 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [2]) 8 2 (((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 2) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [2]) 7 2 (((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk284
      · exact chk285
      · exact chk286
      · exact chk287
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact chk288
      · exact absurd h3 (by decide)
      · exact chk289
      · exact chk290
      · exact chk291
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact chk292
      · exact chk293
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk294 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [3]) 8 3 (((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk296 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [4]) ++ [4]) 7 4 ((((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 4) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk297 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [4]) ++ [5]) 7 5 ((((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 4) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk298 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [4]) ++ [6]) 7 6 ((((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 4) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk299 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [4]) ++ [8]) 7 8 ((((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 4) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk300 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [4]) ++ [10]) 7 10 ((((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 4) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk301 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [4]) ++ [11]) 7 11 ((((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 4) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk302 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [4]) ++ [12]) 7 12 ((((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 4) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk303 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [4]) ++ [13]) 7 13 ((((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 4) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk304 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [4]) ++ [15]) 7 15 ((((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 4) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk305 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [4]) ++ [16]) 7 16 ((((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 4) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk295 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [4]) 8 4 (((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 4) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [4]) 7 4 (((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 4) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk296
      · exact chk297
      · exact chk298
      · exact absurd h3 (by decide)
      · exact chk299
      · exact absurd h3 (by decide)
      · exact chk300
      · exact chk301
      · exact chk302
      · exact chk303
      · exact absurd h3 (by decide)
      · exact chk304
      · exact chk305
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk306 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [5]) 8 5 (((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk307 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [6]) 8 6 (((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk308 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [7]) 8 7 (((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk309 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [8]) 8 8 (((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk310 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [9]) 8 9 (((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk311 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [10]) 8 10 (((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk312 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [11]) 8 11 (((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk313 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [12]) 8 12 (((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk314 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [13]) 8 13 (((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk315 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [14]) 8 14 (((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk316 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [15]) 8 15 (((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk317 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [16]) 8 16 (((((33 - width false 0) - width false 0) - width false 2) - width false 2) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk282 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) 9 2 ((((33 - width false 0) - width false 0) - width false 2) - width false 2) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) 8 2 ((((33 - width false 0) - width false 0) - width false 2) - width false 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk283
      · exact chk294
      · exact chk295
      · exact chk306
      · exact chk307
      · exact chk308
      · exact chk309
      · exact chk310
      · exact chk311
      · exact chk312
      · exact chk313
      · exact chk314
      · exact chk315
      · exact chk316
      · exact chk317
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk319 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [3]) 8 3 (((((33 - width false 0) - width false 0) - width false 2) - width false 3) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk320 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [4]) 8 4 (((((33 - width false 0) - width false 0) - width false 2) - width false 3) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk321 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [5]) 8 5 (((((33 - width false 0) - width false 0) - width false 2) - width false 3) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk322 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [6]) 8 6 (((((33 - width false 0) - width false 0) - width false 2) - width false 3) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk323 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [7]) 8 7 (((((33 - width false 0) - width false 0) - width false 2) - width false 3) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk324 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [8]) 8 8 (((((33 - width false 0) - width false 0) - width false 2) - width false 3) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk325 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [10]) 8 10 (((((33 - width false 0) - width false 0) - width false 2) - width false 3) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk326 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [11]) 8 11 (((((33 - width false 0) - width false 0) - width false 2) - width false 3) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk327 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [12]) 8 12 (((((33 - width false 0) - width false 0) - width false 2) - width false 3) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk328 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [13]) 8 13 (((((33 - width false 0) - width false 0) - width false 2) - width false 3) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk329 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [14]) 8 14 (((((33 - width false 0) - width false 0) - width false 2) - width false 3) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk330 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [15]) 8 15 (((((33 - width false 0) - width false 0) - width false 2) - width false 3) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk331 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [16]) 8 16 (((((33 - width false 0) - width false 0) - width false 2) - width false 3) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk318 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) 9 3 ((((33 - width false 0) - width false 0) - width false 2) - width false 3) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) 8 3 ((((33 - width false 0) - width false 0) - width false 2) - width false 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk319
      · exact chk320
      · exact chk321
      · exact chk322
      · exact chk323
      · exact chk324
      · exact absurd h3 (by decide)
      · exact chk325
      · exact chk326
      · exact chk327
      · exact chk328
      · exact chk329
      · exact chk330
      · exact chk331
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk333 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [4]) 8 4 (((((33 - width false 0) - width false 0) - width false 2) - width false 4) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk334 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [5]) 8 5 (((((33 - width false 0) - width false 0) - width false 2) - width false 4) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk335 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [6]) 8 6 (((((33 - width false 0) - width false 0) - width false 2) - width false 4) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk336 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [7]) 8 7 (((((33 - width false 0) - width false 0) - width false 2) - width false 4) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk337 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [8]) 8 8 (((((33 - width false 0) - width false 0) - width false 2) - width false 4) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk338 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [9]) 8 9 (((((33 - width false 0) - width false 0) - width false 2) - width false 4) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk339 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [10]) 8 10 (((((33 - width false 0) - width false 0) - width false 2) - width false 4) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk340 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [11]) 8 11 (((((33 - width false 0) - width false 0) - width false 2) - width false 4) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk341 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [12]) 8 12 (((((33 - width false 0) - width false 0) - width false 2) - width false 4) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk342 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [13]) 8 13 (((((33 - width false 0) - width false 0) - width false 2) - width false 4) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk343 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [14]) 8 14 (((((33 - width false 0) - width false 0) - width false 2) - width false 4) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk344 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [15]) 8 15 (((((33 - width false 0) - width false 0) - width false 2) - width false 4) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk345 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [16]) 8 16 (((((33 - width false 0) - width false 0) - width false 2) - width false 4) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk332 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) 9 4 ((((33 - width false 0) - width false 0) - width false 2) - width false 4) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) 8 4 ((((33 - width false 0) - width false 0) - width false 2) - width false 4) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk333
      · exact chk334
      · exact chk335
      · exact chk336
      · exact chk337
      · exact chk338
      · exact chk339
      · exact chk340
      · exact chk341
      · exact chk342
      · exact chk343
      · exact chk344
      · exact chk345
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk346 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [5]) 9 5 ((((33 - width false 0) - width false 0) - width false 2) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk347 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [6]) 9 6 ((((33 - width false 0) - width false 0) - width false 2) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk348 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [7]) 9 7 ((((33 - width false 0) - width false 0) - width false 2) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk349 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [8]) 9 8 ((((33 - width false 0) - width false 0) - width false 2) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk350 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [9]) 9 9 ((((33 - width false 0) - width false 0) - width false 2) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk351 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [10]) 9 10 ((((33 - width false 0) - width false 0) - width false 2) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk352 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [11]) 9 11 ((((33 - width false 0) - width false 0) - width false 2) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk353 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [12]) 9 12 ((((33 - width false 0) - width false 0) - width false 2) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk354 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [13]) 9 13 ((((33 - width false 0) - width false 0) - width false 2) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk355 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [14]) 9 14 ((((33 - width false 0) - width false 0) - width false 2) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk356 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [15]) 9 15 ((((33 - width false 0) - width false 0) - width false 2) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk357 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [16]) 9 16 ((((33 - width false 0) - width false 0) - width false 2) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk281 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [2]) 10 2 (((33 - width false 0) - width false 0) - width false 2) = true :=
  checkFrom_split false ((([] ++ [0]) ++ [0]) ++ [2]) 9 2 (((33 - width false 0) - width false 0) - width false 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk282
      · exact chk318
      · exact chk332
      · exact chk346
      · exact chk347
      · exact chk348
      · exact chk349
      · exact chk350
      · exact chk351
      · exact chk352
      · exact chk353
      · exact chk354
      · exact chk355
      · exact chk356
      · exact chk357
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk360 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [3]) 8 3 (((((33 - width false 0) - width false 0) - width false 3) - width false 3) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk361 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [4]) 8 4 (((((33 - width false 0) - width false 0) - width false 3) - width false 3) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk362 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [5]) 8 5 (((((33 - width false 0) - width false 0) - width false 3) - width false 3) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk363 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [6]) 8 6 (((((33 - width false 0) - width false 0) - width false 3) - width false 3) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk364 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [7]) 8 7 (((((33 - width false 0) - width false 0) - width false 3) - width false 3) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk365 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [8]) 8 8 (((((33 - width false 0) - width false 0) - width false 3) - width false 3) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk366 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [10]) 8 10 (((((33 - width false 0) - width false 0) - width false 3) - width false 3) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk367 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [11]) 8 11 (((((33 - width false 0) - width false 0) - width false 3) - width false 3) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk368 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [12]) 8 12 (((((33 - width false 0) - width false 0) - width false 3) - width false 3) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk369 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [13]) 8 13 (((((33 - width false 0) - width false 0) - width false 3) - width false 3) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk370 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [15]) 8 15 (((((33 - width false 0) - width false 0) - width false 3) - width false 3) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk371 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [16]) 8 16 (((((33 - width false 0) - width false 0) - width false 3) - width false 3) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk359 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) 9 3 ((((33 - width false 0) - width false 0) - width false 3) - width false 3) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) 8 3 ((((33 - width false 0) - width false 0) - width false 3) - width false 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk360
      · exact chk361
      · exact chk362
      · exact chk363
      · exact chk364
      · exact chk365
      · exact absurd h3 (by decide)
      · exact chk366
      · exact chk367
      · exact chk368
      · exact chk369
      · exact absurd h3 (by decide)
      · exact chk370
      · exact chk371
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk373 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [4]) ++ [4]) 8 4 (((((33 - width false 0) - width false 0) - width false 3) - width false 4) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk374 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [4]) ++ [5]) 8 5 (((((33 - width false 0) - width false 0) - width false 3) - width false 4) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk375 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [4]) ++ [6]) 8 6 (((((33 - width false 0) - width false 0) - width false 3) - width false 4) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk376 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [4]) ++ [7]) 8 7 (((((33 - width false 0) - width false 0) - width false 3) - width false 4) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk377 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [4]) ++ [8]) 8 8 (((((33 - width false 0) - width false 0) - width false 3) - width false 4) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk378 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [4]) ++ [9]) 8 9 (((((33 - width false 0) - width false 0) - width false 3) - width false 4) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk379 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [4]) ++ [10]) 8 10 (((((33 - width false 0) - width false 0) - width false 3) - width false 4) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk380 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [4]) ++ [11]) 8 11 (((((33 - width false 0) - width false 0) - width false 3) - width false 4) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk381 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [4]) ++ [12]) 8 12 (((((33 - width false 0) - width false 0) - width false 3) - width false 4) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk382 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [4]) ++ [13]) 8 13 (((((33 - width false 0) - width false 0) - width false 3) - width false 4) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk383 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [4]) ++ [14]) 8 14 (((((33 - width false 0) - width false 0) - width false 3) - width false 4) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk384 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [4]) ++ [15]) 8 15 (((((33 - width false 0) - width false 0) - width false 3) - width false 4) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk385 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [4]) ++ [16]) 8 16 (((((33 - width false 0) - width false 0) - width false 3) - width false 4) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk372 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [4]) 9 4 ((((33 - width false 0) - width false 0) - width false 3) - width false 4) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [4]) 8 4 ((((33 - width false 0) - width false 0) - width false 3) - width false 4) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk373
      · exact chk374
      · exact chk375
      · exact chk376
      · exact chk377
      · exact chk378
      · exact chk379
      · exact chk380
      · exact chk381
      · exact chk382
      · exact chk383
      · exact chk384
      · exact chk385
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk386 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [5]) 9 5 ((((33 - width false 0) - width false 0) - width false 3) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk387 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [6]) 9 6 ((((33 - width false 0) - width false 0) - width false 3) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk388 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [7]) 9 7 ((((33 - width false 0) - width false 0) - width false 3) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk389 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [8]) 9 8 ((((33 - width false 0) - width false 0) - width false 3) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk390 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [9]) 9 9 ((((33 - width false 0) - width false 0) - width false 3) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk391 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [10]) 9 10 ((((33 - width false 0) - width false 0) - width false 3) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk392 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [11]) 9 11 ((((33 - width false 0) - width false 0) - width false 3) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk393 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [12]) 9 12 ((((33 - width false 0) - width false 0) - width false 3) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk394 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [13]) 9 13 ((((33 - width false 0) - width false 0) - width false 3) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk395 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [14]) 9 14 ((((33 - width false 0) - width false 0) - width false 3) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk396 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [15]) 9 15 ((((33 - width false 0) - width false 0) - width false 3) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk397 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [16]) 9 16 ((((33 - width false 0) - width false 0) - width false 3) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk358 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [3]) 10 3 (((33 - width false 0) - width false 0) - width false 3) = true :=
  checkFrom_split false ((([] ++ [0]) ++ [0]) ++ [3]) 9 3 (((33 - width false 0) - width false 0) - width false 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk359
      · exact chk372
      · exact chk386
      · exact chk387
      · exact chk388
      · exact chk389
      · exact chk390
      · exact chk391
      · exact chk392
      · exact chk393
      · exact chk394
      · exact chk395
      · exact chk396
      · exact chk397
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk398 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [4]) 10 4 (((33 - width false 0) - width false 0) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk399 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [5]) 10 5 (((33 - width false 0) - width false 0) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk400 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [6]) 10 6 (((33 - width false 0) - width false 0) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk401 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [7]) 10 7 (((33 - width false 0) - width false 0) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk402 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [8]) 10 8 (((33 - width false 0) - width false 0) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk403 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [9]) 10 9 (((33 - width false 0) - width false 0) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk404 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [10]) 10 10 (((33 - width false 0) - width false 0) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk405 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [11]) 10 11 (((33 - width false 0) - width false 0) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk406 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [12]) 10 12 (((33 - width false 0) - width false 0) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk407 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [13]) 10 13 (((33 - width false 0) - width false 0) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk408 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [14]) 10 14 (((33 - width false 0) - width false 0) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk409 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [15]) 10 15 (((33 - width false 0) - width false 0) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk410 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [16]) 10 16 (((33 - width false 0) - width false 0) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk3 : checkFrom false (([] ++ [0]) ++ [0]) 11 0 ((33 - width false 0) - width false 0) = true :=
  checkFrom_split false (([] ++ [0]) ++ [0]) 10 0 ((33 - width false 0) - width false 0) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk4
      · exact chk264
      · exact chk281
      · exact chk358
      · exact chk398
      · exact chk399
      · exact chk400
      · exact chk401
      · exact chk402
      · exact chk403
      · exact chk404
      · exact chk405
      · exact chk406
      · exact chk407
      · exact chk408
      · exact chk409
      · exact chk410
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk412 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [1]) 10 1 (((33 - width false 0) - width false 1) - width false 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk414 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [2]) ++ [2]) 9 2 ((((33 - width false 0) - width false 1) - width false 2) - width false 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk415 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [2]) ++ [3]) 9 3 ((((33 - width false 0) - width false 1) - width false 2) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk416 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [2]) ++ [4]) 9 4 ((((33 - width false 0) - width false 1) - width false 2) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk417 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [2]) ++ [5]) 9 5 ((((33 - width false 0) - width false 1) - width false 2) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk418 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [2]) ++ [6]) 9 6 ((((33 - width false 0) - width false 1) - width false 2) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk419 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [2]) ++ [7]) 9 7 ((((33 - width false 0) - width false 1) - width false 2) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk420 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [2]) ++ [8]) 9 8 ((((33 - width false 0) - width false 1) - width false 2) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk421 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [2]) ++ [10]) 9 10 ((((33 - width false 0) - width false 1) - width false 2) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk422 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [2]) ++ [11]) 9 11 ((((33 - width false 0) - width false 1) - width false 2) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk423 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [2]) ++ [12]) 9 12 ((((33 - width false 0) - width false 1) - width false 2) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk424 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [2]) ++ [13]) 9 13 ((((33 - width false 0) - width false 1) - width false 2) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk425 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [2]) ++ [14]) 9 14 ((((33 - width false 0) - width false 1) - width false 2) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk426 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [2]) ++ [15]) 9 15 ((((33 - width false 0) - width false 1) - width false 2) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk427 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [2]) ++ [16]) 9 16 ((((33 - width false 0) - width false 1) - width false 2) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk413 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [2]) 10 2 (((33 - width false 0) - width false 1) - width false 2) = true :=
  checkFrom_split false ((([] ++ [0]) ++ [1]) ++ [2]) 9 2 (((33 - width false 0) - width false 1) - width false 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk414
      · exact chk415
      · exact chk416
      · exact chk417
      · exact chk418
      · exact chk419
      · exact chk420
      · exact absurd h3 (by decide)
      · exact chk421
      · exact chk422
      · exact chk423
      · exact chk424
      · exact chk425
      · exact chk426
      · exact chk427
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk429 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [3]) 9 3 ((((33 - width false 0) - width false 1) - width false 3) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk430 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [4]) 9 4 ((((33 - width false 0) - width false 1) - width false 3) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk431 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [5]) 9 5 ((((33 - width false 0) - width false 1) - width false 3) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk432 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [6]) 9 6 ((((33 - width false 0) - width false 1) - width false 3) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk433 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [7]) 9 7 ((((33 - width false 0) - width false 1) - width false 3) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk434 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [8]) 9 8 ((((33 - width false 0) - width false 1) - width false 3) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk435 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [10]) 9 10 ((((33 - width false 0) - width false 1) - width false 3) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk436 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [11]) 9 11 ((((33 - width false 0) - width false 1) - width false 3) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk437 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [12]) 9 12 ((((33 - width false 0) - width false 1) - width false 3) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk438 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [13]) 9 13 ((((33 - width false 0) - width false 1) - width false 3) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk439 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [15]) 9 15 ((((33 - width false 0) - width false 1) - width false 3) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk440 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [16]) 9 16 ((((33 - width false 0) - width false 1) - width false 3) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk428 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [3]) 10 3 (((33 - width false 0) - width false 1) - width false 3) = true :=
  checkFrom_split false ((([] ++ [0]) ++ [1]) ++ [3]) 9 3 (((33 - width false 0) - width false 1) - width false 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk429
      · exact chk430
      · exact chk431
      · exact chk432
      · exact chk433
      · exact chk434
      · exact absurd h3 (by decide)
      · exact chk435
      · exact chk436
      · exact chk437
      · exact chk438
      · exact absurd h3 (by decide)
      · exact chk439
      · exact chk440
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk441 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [4]) 10 4 (((33 - width false 0) - width false 1) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk442 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [5]) 10 5 (((33 - width false 0) - width false 1) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk443 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [6]) 10 6 (((33 - width false 0) - width false 1) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk444 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [7]) 10 7 (((33 - width false 0) - width false 1) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk445 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [8]) 10 8 (((33 - width false 0) - width false 1) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk446 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [9]) 10 9 (((33 - width false 0) - width false 1) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk447 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [10]) 10 10 (((33 - width false 0) - width false 1) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk448 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [11]) 10 11 (((33 - width false 0) - width false 1) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk449 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [12]) 10 12 (((33 - width false 0) - width false 1) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk450 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [13]) 10 13 (((33 - width false 0) - width false 1) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk451 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [14]) 10 14 (((33 - width false 0) - width false 1) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk452 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [15]) 10 15 (((33 - width false 0) - width false 1) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk453 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [16]) 10 16 (((33 - width false 0) - width false 1) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk411 : checkFrom false (([] ++ [0]) ++ [1]) 11 1 ((33 - width false 0) - width false 1) = true :=
  checkFrom_split false (([] ++ [0]) ++ [1]) 10 1 ((33 - width false 0) - width false 1) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk412
      · exact chk413
      · exact chk428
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
      · exact chk453
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk457 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [2]) ++ [2]) 8 2 (((((33 - width false 0) - width false 2) - width false 2) - width false 2) - width false 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk458 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [2]) ++ [3]) 8 3 (((((33 - width false 0) - width false 2) - width false 2) - width false 2) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk459 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [2]) ++ [4]) 8 4 (((((33 - width false 0) - width false 2) - width false 2) - width false 2) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk460 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [2]) ++ [5]) 8 5 (((((33 - width false 0) - width false 2) - width false 2) - width false 2) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk461 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [2]) ++ [6]) 8 6 (((((33 - width false 0) - width false 2) - width false 2) - width false 2) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk462 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [2]) ++ [7]) 8 7 (((((33 - width false 0) - width false 2) - width false 2) - width false 2) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk463 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [2]) ++ [8]) 8 8 (((((33 - width false 0) - width false 2) - width false 2) - width false 2) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk464 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [2]) ++ [10]) 8 10 (((((33 - width false 0) - width false 2) - width false 2) - width false 2) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk465 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [2]) ++ [11]) 8 11 (((((33 - width false 0) - width false 2) - width false 2) - width false 2) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk466 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [2]) ++ [12]) 8 12 (((((33 - width false 0) - width false 2) - width false 2) - width false 2) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk467 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [2]) ++ [13]) 8 13 (((((33 - width false 0) - width false 2) - width false 2) - width false 2) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk468 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [2]) ++ [15]) 8 15 (((((33 - width false 0) - width false 2) - width false 2) - width false 2) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk469 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [2]) ++ [16]) 8 16 (((((33 - width false 0) - width false 2) - width false 2) - width false 2) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk456 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [2]) 9 2 ((((33 - width false 0) - width false 2) - width false 2) - width false 2) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [2]) 8 2 ((((33 - width false 0) - width false 2) - width false 2) - width false 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk457
      · exact chk458
      · exact chk459
      · exact chk460
      · exact chk461
      · exact chk462
      · exact chk463
      · exact absurd h3 (by decide)
      · exact chk464
      · exact chk465
      · exact chk466
      · exact chk467
      · exact absurd h3 (by decide)
      · exact chk468
      · exact chk469
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk471 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [3]) ++ [3]) 8 3 (((((33 - width false 0) - width false 2) - width false 2) - width false 3) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk472 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [3]) ++ [4]) 8 4 (((((33 - width false 0) - width false 2) - width false 2) - width false 3) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk473 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [3]) ++ [5]) 8 5 (((((33 - width false 0) - width false 2) - width false 2) - width false 3) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk474 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [3]) ++ [6]) 8 6 (((((33 - width false 0) - width false 2) - width false 2) - width false 3) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk475 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [3]) ++ [7]) 8 7 (((((33 - width false 0) - width false 2) - width false 2) - width false 3) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk476 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [3]) ++ [8]) 8 8 (((((33 - width false 0) - width false 2) - width false 2) - width false 3) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk477 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [3]) ++ [10]) 8 10 (((((33 - width false 0) - width false 2) - width false 2) - width false 3) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk478 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [3]) ++ [11]) 8 11 (((((33 - width false 0) - width false 2) - width false 2) - width false 3) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk479 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [3]) ++ [12]) 8 12 (((((33 - width false 0) - width false 2) - width false 2) - width false 3) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk480 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [3]) ++ [13]) 8 13 (((((33 - width false 0) - width false 2) - width false 2) - width false 3) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk481 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [3]) ++ [15]) 8 15 (((((33 - width false 0) - width false 2) - width false 2) - width false 3) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk482 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [3]) ++ [16]) 8 16 (((((33 - width false 0) - width false 2) - width false 2) - width false 3) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk470 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [3]) 9 3 ((((33 - width false 0) - width false 2) - width false 2) - width false 3) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [3]) 8 3 ((((33 - width false 0) - width false 2) - width false 2) - width false 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk471
      · exact chk472
      · exact chk473
      · exact chk474
      · exact chk475
      · exact chk476
      · exact absurd h3 (by decide)
      · exact chk477
      · exact chk478
      · exact chk479
      · exact chk480
      · exact absurd h3 (by decide)
      · exact chk481
      · exact chk482
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk484 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [4]) ++ [4]) 8 4 (((((33 - width false 0) - width false 2) - width false 2) - width false 4) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk485 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [4]) ++ [5]) 8 5 (((((33 - width false 0) - width false 2) - width false 2) - width false 4) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk486 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [4]) ++ [6]) 8 6 (((((33 - width false 0) - width false 2) - width false 2) - width false 4) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk487 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [4]) ++ [7]) 8 7 (((((33 - width false 0) - width false 2) - width false 2) - width false 4) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk488 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [4]) ++ [8]) 8 8 (((((33 - width false 0) - width false 2) - width false 2) - width false 4) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk489 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [4]) ++ [9]) 8 9 (((((33 - width false 0) - width false 2) - width false 2) - width false 4) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk490 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [4]) ++ [10]) 8 10 (((((33 - width false 0) - width false 2) - width false 2) - width false 4) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk491 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [4]) ++ [11]) 8 11 (((((33 - width false 0) - width false 2) - width false 2) - width false 4) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk492 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [4]) ++ [12]) 8 12 (((((33 - width false 0) - width false 2) - width false 2) - width false 4) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk493 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [4]) ++ [13]) 8 13 (((((33 - width false 0) - width false 2) - width false 2) - width false 4) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk494 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [4]) ++ [14]) 8 14 (((((33 - width false 0) - width false 2) - width false 2) - width false 4) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk495 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [4]) ++ [15]) 8 15 (((((33 - width false 0) - width false 2) - width false 2) - width false 4) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk496 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [4]) ++ [16]) 8 16 (((((33 - width false 0) - width false 2) - width false 2) - width false 4) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk483 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [4]) 9 4 ((((33 - width false 0) - width false 2) - width false 2) - width false 4) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [4]) 8 4 ((((33 - width false 0) - width false 2) - width false 2) - width false 4) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk484
      · exact chk485
      · exact chk486
      · exact chk487
      · exact chk488
      · exact chk489
      · exact chk490
      · exact chk491
      · exact chk492
      · exact chk493
      · exact chk494
      · exact chk495
      · exact chk496
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk497 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [5]) 9 5 ((((33 - width false 0) - width false 2) - width false 2) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk498 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [6]) 9 6 ((((33 - width false 0) - width false 2) - width false 2) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk499 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [7]) 9 7 ((((33 - width false 0) - width false 2) - width false 2) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk500 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [8]) 9 8 ((((33 - width false 0) - width false 2) - width false 2) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk501 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [9]) 9 9 ((((33 - width false 0) - width false 2) - width false 2) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk502 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [10]) 9 10 ((((33 - width false 0) - width false 2) - width false 2) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk503 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [11]) 9 11 ((((33 - width false 0) - width false 2) - width false 2) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk504 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [12]) 9 12 ((((33 - width false 0) - width false 2) - width false 2) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk505 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [13]) 9 13 ((((33 - width false 0) - width false 2) - width false 2) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk506 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [14]) 9 14 ((((33 - width false 0) - width false 2) - width false 2) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk507 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [15]) 9 15 ((((33 - width false 0) - width false 2) - width false 2) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk508 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [16]) 9 16 ((((33 - width false 0) - width false 2) - width false 2) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk455 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [2]) 10 2 (((33 - width false 0) - width false 2) - width false 2) = true :=
  checkFrom_split false ((([] ++ [0]) ++ [2]) ++ [2]) 9 2 (((33 - width false 0) - width false 2) - width false 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk456
      · exact chk470
      · exact chk483
      · exact chk497
      · exact chk498
      · exact chk499
      · exact chk500
      · exact chk501
      · exact chk502
      · exact chk503
      · exact chk504
      · exact chk505
      · exact chk506
      · exact chk507
      · exact chk508
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk511 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [3]) ++ [3]) ++ [3]) 8 3 (((((33 - width false 0) - width false 2) - width false 3) - width false 3) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk512 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [3]) ++ [3]) ++ [4]) 8 4 (((((33 - width false 0) - width false 2) - width false 3) - width false 3) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk513 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [3]) ++ [3]) ++ [5]) 8 5 (((((33 - width false 0) - width false 2) - width false 3) - width false 3) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk514 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [3]) ++ [3]) ++ [6]) 8 6 (((((33 - width false 0) - width false 2) - width false 3) - width false 3) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk515 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [3]) ++ [3]) ++ [8]) 8 8 (((((33 - width false 0) - width false 2) - width false 3) - width false 3) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk516 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [3]) ++ [3]) ++ [10]) 8 10 (((((33 - width false 0) - width false 2) - width false 3) - width false 3) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk517 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [3]) ++ [3]) ++ [11]) 8 11 (((((33 - width false 0) - width false 2) - width false 3) - width false 3) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk518 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [3]) ++ [3]) ++ [12]) 8 12 (((((33 - width false 0) - width false 2) - width false 3) - width false 3) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk519 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [3]) ++ [3]) ++ [13]) 8 13 (((((33 - width false 0) - width false 2) - width false 3) - width false 3) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk520 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [3]) ++ [3]) ++ [15]) 8 15 (((((33 - width false 0) - width false 2) - width false 3) - width false 3) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk521 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [3]) ++ [3]) ++ [16]) 8 16 (((((33 - width false 0) - width false 2) - width false 3) - width false 3) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk510 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [3]) 9 3 ((((33 - width false 0) - width false 2) - width false 3) - width false 3) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [3]) 8 3 ((((33 - width false 0) - width false 2) - width false 3) - width false 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk511
      · exact chk512
      · exact chk513
      · exact chk514
      · exact absurd h3 (by decide)
      · exact chk515
      · exact absurd h3 (by decide)
      · exact chk516
      · exact chk517
      · exact chk518
      · exact chk519
      · exact absurd h3 (by decide)
      · exact chk520
      · exact chk521
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk522 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [4]) 9 4 ((((33 - width false 0) - width false 2) - width false 3) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk523 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [5]) 9 5 ((((33 - width false 0) - width false 2) - width false 3) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk524 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [6]) 9 6 ((((33 - width false 0) - width false 2) - width false 3) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk525 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [7]) 9 7 ((((33 - width false 0) - width false 2) - width false 3) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk526 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [8]) 9 8 ((((33 - width false 0) - width false 2) - width false 3) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk527 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [9]) 9 9 ((((33 - width false 0) - width false 2) - width false 3) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk528 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [10]) 9 10 ((((33 - width false 0) - width false 2) - width false 3) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk529 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [11]) 9 11 ((((33 - width false 0) - width false 2) - width false 3) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk530 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [12]) 9 12 ((((33 - width false 0) - width false 2) - width false 3) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk531 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [13]) 9 13 ((((33 - width false 0) - width false 2) - width false 3) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk532 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [14]) 9 14 ((((33 - width false 0) - width false 2) - width false 3) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk533 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [15]) 9 15 ((((33 - width false 0) - width false 2) - width false 3) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk534 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [16]) 9 16 ((((33 - width false 0) - width false 2) - width false 3) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk509 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [3]) 10 3 (((33 - width false 0) - width false 2) - width false 3) = true :=
  checkFrom_split false ((([] ++ [0]) ++ [2]) ++ [3]) 9 3 (((33 - width false 0) - width false 2) - width false 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk510
      · exact chk522
      · exact chk523
      · exact chk524
      · exact chk525
      · exact chk526
      · exact chk527
      · exact chk528
      · exact chk529
      · exact chk530
      · exact chk531
      · exact chk532
      · exact chk533
      · exact chk534
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk535 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [4]) 10 4 (((33 - width false 0) - width false 2) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk536 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [5]) 10 5 (((33 - width false 0) - width false 2) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk537 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [6]) 10 6 (((33 - width false 0) - width false 2) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk538 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [7]) 10 7 (((33 - width false 0) - width false 2) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk539 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [8]) 10 8 (((33 - width false 0) - width false 2) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk540 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [9]) 10 9 (((33 - width false 0) - width false 2) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk541 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [10]) 10 10 (((33 - width false 0) - width false 2) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk542 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [11]) 10 11 (((33 - width false 0) - width false 2) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk543 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [12]) 10 12 (((33 - width false 0) - width false 2) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk544 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [13]) 10 13 (((33 - width false 0) - width false 2) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk545 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [14]) 10 14 (((33 - width false 0) - width false 2) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk546 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [15]) 10 15 (((33 - width false 0) - width false 2) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk547 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [16]) 10 16 (((33 - width false 0) - width false 2) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk454 : checkFrom false (([] ++ [0]) ++ [2]) 11 2 ((33 - width false 0) - width false 2) = true :=
  checkFrom_split false (([] ++ [0]) ++ [2]) 10 2 ((33 - width false 0) - width false 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk455
      · exact chk509
      · exact chk535
      · exact chk536
      · exact chk537
      · exact chk538
      · exact chk539
      · exact chk540
      · exact chk541
      · exact chk542
      · exact chk543
      · exact chk544
      · exact chk545
      · exact chk546
      · exact chk547
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk550 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [3]) 9 3 ((((33 - width false 0) - width false 3) - width false 3) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk551 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [4]) 9 4 ((((33 - width false 0) - width false 3) - width false 3) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk552 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [5]) 9 5 ((((33 - width false 0) - width false 3) - width false 3) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk553 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [6]) 9 6 ((((33 - width false 0) - width false 3) - width false 3) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk554 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [7]) 9 7 ((((33 - width false 0) - width false 3) - width false 3) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk555 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [8]) 9 8 ((((33 - width false 0) - width false 3) - width false 3) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk556 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [9]) 9 9 ((((33 - width false 0) - width false 3) - width false 3) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk557 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [10]) 9 10 ((((33 - width false 0) - width false 3) - width false 3) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk558 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [11]) 9 11 ((((33 - width false 0) - width false 3) - width false 3) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk559 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [12]) 9 12 ((((33 - width false 0) - width false 3) - width false 3) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk560 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [13]) 9 13 ((((33 - width false 0) - width false 3) - width false 3) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk561 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [14]) 9 14 ((((33 - width false 0) - width false 3) - width false 3) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk562 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [15]) 9 15 ((((33 - width false 0) - width false 3) - width false 3) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk563 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [16]) 9 16 ((((33 - width false 0) - width false 3) - width false 3) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk549 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [3]) 10 3 (((33 - width false 0) - width false 3) - width false 3) = true :=
  checkFrom_split false ((([] ++ [0]) ++ [3]) ++ [3]) 9 3 (((33 - width false 0) - width false 3) - width false 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk550
      · exact chk551
      · exact chk552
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
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk564 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [4]) 10 4 (((33 - width false 0) - width false 3) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk565 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [5]) 10 5 (((33 - width false 0) - width false 3) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk566 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [6]) 10 6 (((33 - width false 0) - width false 3) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk567 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [7]) 10 7 (((33 - width false 0) - width false 3) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk568 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [8]) 10 8 (((33 - width false 0) - width false 3) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk569 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [9]) 10 9 (((33 - width false 0) - width false 3) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk570 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [10]) 10 10 (((33 - width false 0) - width false 3) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk571 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [11]) 10 11 (((33 - width false 0) - width false 3) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk572 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [12]) 10 12 (((33 - width false 0) - width false 3) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk573 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [13]) 10 13 (((33 - width false 0) - width false 3) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk574 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [14]) 10 14 (((33 - width false 0) - width false 3) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk575 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [15]) 10 15 (((33 - width false 0) - width false 3) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk576 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [16]) 10 16 (((33 - width false 0) - width false 3) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk548 : checkFrom false (([] ++ [0]) ++ [3]) 11 3 ((33 - width false 0) - width false 3) = true :=
  checkFrom_split false (([] ++ [0]) ++ [3]) 10 3 ((33 - width false 0) - width false 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk549
      · exact chk564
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
      · exact chk576
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk577 : checkFrom false (([] ++ [0]) ++ [4]) 11 4 ((33 - width false 0) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk578 : checkFrom false (([] ++ [0]) ++ [5]) 11 5 ((33 - width false 0) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk579 : checkFrom false (([] ++ [0]) ++ [6]) 11 6 ((33 - width false 0) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk580 : checkFrom false (([] ++ [0]) ++ [7]) 11 7 ((33 - width false 0) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk581 : checkFrom false (([] ++ [0]) ++ [8]) 11 8 ((33 - width false 0) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk582 : checkFrom false (([] ++ [0]) ++ [9]) 11 9 ((33 - width false 0) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk583 : checkFrom false (([] ++ [0]) ++ [10]) 11 10 ((33 - width false 0) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk584 : checkFrom false (([] ++ [0]) ++ [11]) 11 11 ((33 - width false 0) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk585 : checkFrom false (([] ++ [0]) ++ [12]) 11 12 ((33 - width false 0) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk586 : checkFrom false (([] ++ [0]) ++ [13]) 11 13 ((33 - width false 0) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk587 : checkFrom false (([] ++ [0]) ++ [14]) 11 14 ((33 - width false 0) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk588 : checkFrom false (([] ++ [0]) ++ [15]) 11 15 ((33 - width false 0) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk589 : checkFrom false (([] ++ [0]) ++ [16]) 11 16 ((33 - width false 0) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk2 : checkFrom false ([] ++ [0]) 12 0 (33 - width false 0) = true :=
  checkFrom_split false ([] ++ [0]) 11 0 (33 - width false 0) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk3
      · exact chk411
      · exact chk454
      · exact chk548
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
      · exact chk587
      · exact chk588
      · exact chk589
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk592 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [1]) 10 1 (((33 - width false 1) - width false 1) - width false 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk593 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [2]) 10 2 (((33 - width false 1) - width false 1) - width false 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk594 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [3]) 10 3 (((33 - width false 1) - width false 1) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk595 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [4]) 10 4 (((33 - width false 1) - width false 1) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk596 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [5]) 10 5 (((33 - width false 1) - width false 1) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk597 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [6]) 10 6 (((33 - width false 1) - width false 1) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk598 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [7]) 10 7 (((33 - width false 1) - width false 1) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk599 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [8]) 10 8 (((33 - width false 1) - width false 1) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk600 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [10]) 10 10 (((33 - width false 1) - width false 1) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk601 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [11]) 10 11 (((33 - width false 1) - width false 1) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk602 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [12]) 10 12 (((33 - width false 1) - width false 1) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk603 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [13]) 10 13 (((33 - width false 1) - width false 1) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk604 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [15]) 10 15 (((33 - width false 1) - width false 1) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk605 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [16]) 10 16 (((33 - width false 1) - width false 1) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk591 : checkFrom false (([] ++ [1]) ++ [1]) 11 1 ((33 - width false 1) - width false 1) = true :=
  checkFrom_split false (([] ++ [1]) ++ [1]) 10 1 ((33 - width false 1) - width false 1) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk592
      · exact chk593
      · exact chk594
      · exact chk595
      · exact chk596
      · exact chk597
      · exact chk598
      · exact chk599
      · exact absurd h3 (by decide)
      · exact chk600
      · exact chk601
      · exact chk602
      · exact chk603
      · exact absurd h3 (by decide)
      · exact chk604
      · exact chk605
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk608 : checkFrom false (((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) 9 2 ((((33 - width false 1) - width false 2) - width false 2) - width false 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk609 : checkFrom false (((([] ++ [1]) ++ [2]) ++ [2]) ++ [3]) 9 3 ((((33 - width false 1) - width false 2) - width false 2) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk610 : checkFrom false (((([] ++ [1]) ++ [2]) ++ [2]) ++ [4]) 9 4 ((((33 - width false 1) - width false 2) - width false 2) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk611 : checkFrom false (((([] ++ [1]) ++ [2]) ++ [2]) ++ [5]) 9 5 ((((33 - width false 1) - width false 2) - width false 2) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk612 : checkFrom false (((([] ++ [1]) ++ [2]) ++ [2]) ++ [6]) 9 6 ((((33 - width false 1) - width false 2) - width false 2) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk613 : checkFrom false (((([] ++ [1]) ++ [2]) ++ [2]) ++ [7]) 9 7 ((((33 - width false 1) - width false 2) - width false 2) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk614 : checkFrom false (((([] ++ [1]) ++ [2]) ++ [2]) ++ [8]) 9 8 ((((33 - width false 1) - width false 2) - width false 2) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk615 : checkFrom false (((([] ++ [1]) ++ [2]) ++ [2]) ++ [10]) 9 10 ((((33 - width false 1) - width false 2) - width false 2) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk616 : checkFrom false (((([] ++ [1]) ++ [2]) ++ [2]) ++ [11]) 9 11 ((((33 - width false 1) - width false 2) - width false 2) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk617 : checkFrom false (((([] ++ [1]) ++ [2]) ++ [2]) ++ [12]) 9 12 ((((33 - width false 1) - width false 2) - width false 2) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk618 : checkFrom false (((([] ++ [1]) ++ [2]) ++ [2]) ++ [13]) 9 13 ((((33 - width false 1) - width false 2) - width false 2) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk619 : checkFrom false (((([] ++ [1]) ++ [2]) ++ [2]) ++ [15]) 9 15 ((((33 - width false 1) - width false 2) - width false 2) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk620 : checkFrom false (((([] ++ [1]) ++ [2]) ++ [2]) ++ [16]) 9 16 ((((33 - width false 1) - width false 2) - width false 2) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk607 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [2]) 10 2 (((33 - width false 1) - width false 2) - width false 2) = true :=
  checkFrom_split false ((([] ++ [1]) ++ [2]) ++ [2]) 9 2 (((33 - width false 1) - width false 2) - width false 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk608
      · exact chk609
      · exact chk610
      · exact chk611
      · exact chk612
      · exact chk613
      · exact chk614
      · exact absurd h3 (by decide)
      · exact chk615
      · exact chk616
      · exact chk617
      · exact chk618
      · exact absurd h3 (by decide)
      · exact chk619
      · exact chk620
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk621 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [3]) 10 3 (((33 - width false 1) - width false 2) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk622 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [4]) 10 4 (((33 - width false 1) - width false 2) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk623 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [5]) 10 5 (((33 - width false 1) - width false 2) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk624 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [6]) 10 6 (((33 - width false 1) - width false 2) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk625 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [7]) 10 7 (((33 - width false 1) - width false 2) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk626 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [8]) 10 8 (((33 - width false 1) - width false 2) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk627 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [9]) 10 9 (((33 - width false 1) - width false 2) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk628 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [10]) 10 10 (((33 - width false 1) - width false 2) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk629 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [11]) 10 11 (((33 - width false 1) - width false 2) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk630 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [12]) 10 12 (((33 - width false 1) - width false 2) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk631 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [13]) 10 13 (((33 - width false 1) - width false 2) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk632 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [14]) 10 14 (((33 - width false 1) - width false 2) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk633 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [15]) 10 15 (((33 - width false 1) - width false 2) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk634 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [16]) 10 16 (((33 - width false 1) - width false 2) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk606 : checkFrom false (([] ++ [1]) ++ [2]) 11 2 ((33 - width false 1) - width false 2) = true :=
  checkFrom_split false (([] ++ [1]) ++ [2]) 10 2 ((33 - width false 1) - width false 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk607
      · exact chk621
      · exact chk622
      · exact chk623
      · exact chk624
      · exact chk625
      · exact chk626
      · exact chk627
      · exact chk628
      · exact chk629
      · exact chk630
      · exact chk631
      · exact chk632
      · exact chk633
      · exact chk634
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk636 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [3]) 10 3 (((33 - width false 1) - width false 3) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk637 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [4]) 10 4 (((33 - width false 1) - width false 3) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk638 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [5]) 10 5 (((33 - width false 1) - width false 3) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk639 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [6]) 10 6 (((33 - width false 1) - width false 3) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk640 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [7]) 10 7 (((33 - width false 1) - width false 3) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk641 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [8]) 10 8 (((33 - width false 1) - width false 3) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk642 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [9]) 10 9 (((33 - width false 1) - width false 3) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk643 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [10]) 10 10 (((33 - width false 1) - width false 3) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk644 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [11]) 10 11 (((33 - width false 1) - width false 3) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk645 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [12]) 10 12 (((33 - width false 1) - width false 3) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk646 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [13]) 10 13 (((33 - width false 1) - width false 3) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk647 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [14]) 10 14 (((33 - width false 1) - width false 3) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk648 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [15]) 10 15 (((33 - width false 1) - width false 3) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk649 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [16]) 10 16 (((33 - width false 1) - width false 3) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk635 : checkFrom false (([] ++ [1]) ++ [3]) 11 3 ((33 - width false 1) - width false 3) = true :=
  checkFrom_split false (([] ++ [1]) ++ [3]) 10 3 ((33 - width false 1) - width false 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk636
      · exact chk637
      · exact chk638
      · exact chk639
      · exact chk640
      · exact chk641
      · exact chk642
      · exact chk643
      · exact chk644
      · exact chk645
      · exact chk646
      · exact chk647
      · exact chk648
      · exact chk649
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk650 : checkFrom false (([] ++ [1]) ++ [4]) 11 4 ((33 - width false 1) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk651 : checkFrom false (([] ++ [1]) ++ [5]) 11 5 ((33 - width false 1) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk652 : checkFrom false (([] ++ [1]) ++ [6]) 11 6 ((33 - width false 1) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk653 : checkFrom false (([] ++ [1]) ++ [7]) 11 7 ((33 - width false 1) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk654 : checkFrom false (([] ++ [1]) ++ [8]) 11 8 ((33 - width false 1) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk655 : checkFrom false (([] ++ [1]) ++ [9]) 11 9 ((33 - width false 1) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk656 : checkFrom false (([] ++ [1]) ++ [10]) 11 10 ((33 - width false 1) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk657 : checkFrom false (([] ++ [1]) ++ [11]) 11 11 ((33 - width false 1) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk658 : checkFrom false (([] ++ [1]) ++ [12]) 11 12 ((33 - width false 1) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk659 : checkFrom false (([] ++ [1]) ++ [13]) 11 13 ((33 - width false 1) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk660 : checkFrom false (([] ++ [1]) ++ [14]) 11 14 ((33 - width false 1) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk661 : checkFrom false (([] ++ [1]) ++ [15]) 11 15 ((33 - width false 1) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk662 : checkFrom false (([] ++ [1]) ++ [16]) 11 16 ((33 - width false 1) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk590 : checkFrom false ([] ++ [1]) 12 1 (33 - width false 1) = true :=
  checkFrom_split false ([] ++ [1]) 11 1 (33 - width false 1) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk591
      · exact chk606
      · exact chk635
      · exact chk650
      · exact chk651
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
theorem chk667 : checkFrom false ((((([] ++ [2]) ++ [2]) ++ [2]) ++ [2]) ++ [2]) 8 2 (((((33 - width false 2) - width false 2) - width false 2) - width false 2) - width false 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk668 : checkFrom false ((((([] ++ [2]) ++ [2]) ++ [2]) ++ [2]) ++ [3]) 8 3 (((((33 - width false 2) - width false 2) - width false 2) - width false 2) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk669 : checkFrom false ((((([] ++ [2]) ++ [2]) ++ [2]) ++ [2]) ++ [4]) 8 4 (((((33 - width false 2) - width false 2) - width false 2) - width false 2) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk670 : checkFrom false ((((([] ++ [2]) ++ [2]) ++ [2]) ++ [2]) ++ [5]) 8 5 (((((33 - width false 2) - width false 2) - width false 2) - width false 2) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk671 : checkFrom false ((((([] ++ [2]) ++ [2]) ++ [2]) ++ [2]) ++ [6]) 8 6 (((((33 - width false 2) - width false 2) - width false 2) - width false 2) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk672 : checkFrom false ((((([] ++ [2]) ++ [2]) ++ [2]) ++ [2]) ++ [8]) 8 8 (((((33 - width false 2) - width false 2) - width false 2) - width false 2) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk673 : checkFrom false ((((([] ++ [2]) ++ [2]) ++ [2]) ++ [2]) ++ [10]) 8 10 (((((33 - width false 2) - width false 2) - width false 2) - width false 2) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk674 : checkFrom false ((((([] ++ [2]) ++ [2]) ++ [2]) ++ [2]) ++ [11]) 8 11 (((((33 - width false 2) - width false 2) - width false 2) - width false 2) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk675 : checkFrom false ((((([] ++ [2]) ++ [2]) ++ [2]) ++ [2]) ++ [12]) 8 12 (((((33 - width false 2) - width false 2) - width false 2) - width false 2) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk676 : checkFrom false ((((([] ++ [2]) ++ [2]) ++ [2]) ++ [2]) ++ [13]) 8 13 (((((33 - width false 2) - width false 2) - width false 2) - width false 2) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk677 : checkFrom false ((((([] ++ [2]) ++ [2]) ++ [2]) ++ [2]) ++ [15]) 8 15 (((((33 - width false 2) - width false 2) - width false 2) - width false 2) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk678 : checkFrom false ((((([] ++ [2]) ++ [2]) ++ [2]) ++ [2]) ++ [16]) 8 16 (((((33 - width false 2) - width false 2) - width false 2) - width false 2) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk666 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [2]) 9 2 ((((33 - width false 2) - width false 2) - width false 2) - width false 2) = true :=
  checkFrom_split false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [2]) 8 2 ((((33 - width false 2) - width false 2) - width false 2) - width false 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk667
      · exact chk668
      · exact chk669
      · exact chk670
      · exact chk671
      · exact absurd h3 (by decide)
      · exact chk672
      · exact absurd h3 (by decide)
      · exact chk673
      · exact chk674
      · exact chk675
      · exact chk676
      · exact absurd h3 (by decide)
      · exact chk677
      · exact chk678
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk679 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [3]) 9 3 ((((33 - width false 2) - width false 2) - width false 2) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk680 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [4]) 9 4 ((((33 - width false 2) - width false 2) - width false 2) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk681 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [5]) 9 5 ((((33 - width false 2) - width false 2) - width false 2) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk682 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [6]) 9 6 ((((33 - width false 2) - width false 2) - width false 2) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk683 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [7]) 9 7 ((((33 - width false 2) - width false 2) - width false 2) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk684 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [8]) 9 8 ((((33 - width false 2) - width false 2) - width false 2) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk685 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [9]) 9 9 ((((33 - width false 2) - width false 2) - width false 2) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk686 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [10]) 9 10 ((((33 - width false 2) - width false 2) - width false 2) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk687 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [11]) 9 11 ((((33 - width false 2) - width false 2) - width false 2) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk688 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [12]) 9 12 ((((33 - width false 2) - width false 2) - width false 2) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk689 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [13]) 9 13 ((((33 - width false 2) - width false 2) - width false 2) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk690 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [14]) 9 14 ((((33 - width false 2) - width false 2) - width false 2) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk691 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [15]) 9 15 ((((33 - width false 2) - width false 2) - width false 2) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk692 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [16]) 9 16 ((((33 - width false 2) - width false 2) - width false 2) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk665 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [2]) 10 2 (((33 - width false 2) - width false 2) - width false 2) = true :=
  checkFrom_split false ((([] ++ [2]) ++ [2]) ++ [2]) 9 2 (((33 - width false 2) - width false 2) - width false 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk666
      · exact chk679
      · exact chk680
      · exact chk681
      · exact chk682
      · exact chk683
      · exact chk684
      · exact chk685
      · exact chk686
      · exact chk687
      · exact chk688
      · exact chk689
      · exact chk690
      · exact chk691
      · exact chk692
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk694 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [3]) ++ [3]) 9 3 ((((33 - width false 2) - width false 2) - width false 3) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk695 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [3]) ++ [4]) 9 4 ((((33 - width false 2) - width false 2) - width false 3) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk696 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [3]) ++ [5]) 9 5 ((((33 - width false 2) - width false 2) - width false 3) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk697 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [3]) ++ [6]) 9 6 ((((33 - width false 2) - width false 2) - width false 3) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk698 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [3]) ++ [7]) 9 7 ((((33 - width false 2) - width false 2) - width false 3) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk699 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [3]) ++ [8]) 9 8 ((((33 - width false 2) - width false 2) - width false 3) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk700 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [3]) ++ [9]) 9 9 ((((33 - width false 2) - width false 2) - width false 3) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk701 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [3]) ++ [10]) 9 10 ((((33 - width false 2) - width false 2) - width false 3) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk702 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [3]) ++ [11]) 9 11 ((((33 - width false 2) - width false 2) - width false 3) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk703 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [3]) ++ [12]) 9 12 ((((33 - width false 2) - width false 2) - width false 3) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk704 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [3]) ++ [13]) 9 13 ((((33 - width false 2) - width false 2) - width false 3) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk705 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [3]) ++ [14]) 9 14 ((((33 - width false 2) - width false 2) - width false 3) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk706 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [3]) ++ [15]) 9 15 ((((33 - width false 2) - width false 2) - width false 3) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk707 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [3]) ++ [16]) 9 16 ((((33 - width false 2) - width false 2) - width false 3) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk693 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [3]) 10 3 (((33 - width false 2) - width false 2) - width false 3) = true :=
  checkFrom_split false ((([] ++ [2]) ++ [2]) ++ [3]) 9 3 (((33 - width false 2) - width false 2) - width false 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk694
      · exact chk695
      · exact chk696
      · exact chk697
      · exact chk698
      · exact chk699
      · exact chk700
      · exact chk701
      · exact chk702
      · exact chk703
      · exact chk704
      · exact chk705
      · exact chk706
      · exact chk707
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk708 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [4]) 10 4 (((33 - width false 2) - width false 2) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk709 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [5]) 10 5 (((33 - width false 2) - width false 2) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk710 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [6]) 10 6 (((33 - width false 2) - width false 2) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk711 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [7]) 10 7 (((33 - width false 2) - width false 2) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk712 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [8]) 10 8 (((33 - width false 2) - width false 2) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk713 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [9]) 10 9 (((33 - width false 2) - width false 2) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk714 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [10]) 10 10 (((33 - width false 2) - width false 2) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk715 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [11]) 10 11 (((33 - width false 2) - width false 2) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk716 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [12]) 10 12 (((33 - width false 2) - width false 2) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk717 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [13]) 10 13 (((33 - width false 2) - width false 2) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk718 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [14]) 10 14 (((33 - width false 2) - width false 2) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk719 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [15]) 10 15 (((33 - width false 2) - width false 2) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk720 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [16]) 10 16 (((33 - width false 2) - width false 2) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk664 : checkFrom false (([] ++ [2]) ++ [2]) 11 2 ((33 - width false 2) - width false 2) = true :=
  checkFrom_split false (([] ++ [2]) ++ [2]) 10 2 ((33 - width false 2) - width false 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk665
      · exact chk693
      · exact chk708
      · exact chk709
      · exact chk710
      · exact chk711
      · exact chk712
      · exact chk713
      · exact chk714
      · exact chk715
      · exact chk716
      · exact chk717
      · exact chk718
      · exact chk719
      · exact chk720
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk723 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [3]) 9 3 ((((33 - width false 2) - width false 3) - width false 3) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk724 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [4]) 9 4 ((((33 - width false 2) - width false 3) - width false 3) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk725 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [5]) 9 5 ((((33 - width false 2) - width false 3) - width false 3) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk726 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [6]) 9 6 ((((33 - width false 2) - width false 3) - width false 3) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk727 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [7]) 9 7 ((((33 - width false 2) - width false 3) - width false 3) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk728 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [8]) 9 8 ((((33 - width false 2) - width false 3) - width false 3) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk729 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [9]) 9 9 ((((33 - width false 2) - width false 3) - width false 3) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk730 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [10]) 9 10 ((((33 - width false 2) - width false 3) - width false 3) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk731 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [11]) 9 11 ((((33 - width false 2) - width false 3) - width false 3) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk732 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [12]) 9 12 ((((33 - width false 2) - width false 3) - width false 3) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk733 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [13]) 9 13 ((((33 - width false 2) - width false 3) - width false 3) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk734 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [14]) 9 14 ((((33 - width false 2) - width false 3) - width false 3) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk735 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [15]) 9 15 ((((33 - width false 2) - width false 3) - width false 3) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk736 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [16]) 9 16 ((((33 - width false 2) - width false 3) - width false 3) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk722 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [3]) 10 3 (((33 - width false 2) - width false 3) - width false 3) = true :=
  checkFrom_split false ((([] ++ [2]) ++ [3]) ++ [3]) 9 3 (((33 - width false 2) - width false 3) - width false 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk723
      · exact chk724
      · exact chk725
      · exact chk726
      · exact chk727
      · exact chk728
      · exact chk729
      · exact chk730
      · exact chk731
      · exact chk732
      · exact chk733
      · exact chk734
      · exact chk735
      · exact chk736
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk737 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [4]) 10 4 (((33 - width false 2) - width false 3) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk738 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [5]) 10 5 (((33 - width false 2) - width false 3) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk739 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [6]) 10 6 (((33 - width false 2) - width false 3) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk740 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [7]) 10 7 (((33 - width false 2) - width false 3) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk741 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [8]) 10 8 (((33 - width false 2) - width false 3) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk742 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [9]) 10 9 (((33 - width false 2) - width false 3) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk743 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [10]) 10 10 (((33 - width false 2) - width false 3) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk744 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [11]) 10 11 (((33 - width false 2) - width false 3) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk745 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [12]) 10 12 (((33 - width false 2) - width false 3) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk746 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [13]) 10 13 (((33 - width false 2) - width false 3) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk747 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [14]) 10 14 (((33 - width false 2) - width false 3) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk748 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [15]) 10 15 (((33 - width false 2) - width false 3) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk749 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [16]) 10 16 (((33 - width false 2) - width false 3) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk721 : checkFrom false (([] ++ [2]) ++ [3]) 11 3 ((33 - width false 2) - width false 3) = true :=
  checkFrom_split false (([] ++ [2]) ++ [3]) 10 3 ((33 - width false 2) - width false 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk722
      · exact chk737
      · exact chk738
      · exact chk739
      · exact chk740
      · exact chk741
      · exact chk742
      · exact chk743
      · exact chk744
      · exact chk745
      · exact chk746
      · exact chk747
      · exact chk748
      · exact chk749
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk750 : checkFrom false (([] ++ [2]) ++ [4]) 11 4 ((33 - width false 2) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk751 : checkFrom false (([] ++ [2]) ++ [5]) 11 5 ((33 - width false 2) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk752 : checkFrom false (([] ++ [2]) ++ [6]) 11 6 ((33 - width false 2) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk753 : checkFrom false (([] ++ [2]) ++ [7]) 11 7 ((33 - width false 2) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk754 : checkFrom false (([] ++ [2]) ++ [8]) 11 8 ((33 - width false 2) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk755 : checkFrom false (([] ++ [2]) ++ [9]) 11 9 ((33 - width false 2) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk756 : checkFrom false (([] ++ [2]) ++ [10]) 11 10 ((33 - width false 2) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk757 : checkFrom false (([] ++ [2]) ++ [11]) 11 11 ((33 - width false 2) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk758 : checkFrom false (([] ++ [2]) ++ [12]) 11 12 ((33 - width false 2) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk759 : checkFrom false (([] ++ [2]) ++ [13]) 11 13 ((33 - width false 2) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk760 : checkFrom false (([] ++ [2]) ++ [14]) 11 14 ((33 - width false 2) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk761 : checkFrom false (([] ++ [2]) ++ [15]) 11 15 ((33 - width false 2) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk762 : checkFrom false (([] ++ [2]) ++ [16]) 11 16 ((33 - width false 2) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk663 : checkFrom false ([] ++ [2]) 12 2 (33 - width false 2) = true :=
  checkFrom_split false ([] ++ [2]) 11 2 (33 - width false 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk664
      · exact chk721
      · exact chk750
      · exact chk751
      · exact chk752
      · exact chk753
      · exact chk754
      · exact chk755
      · exact chk756
      · exact chk757
      · exact chk758
      · exact chk759
      · exact chk760
      · exact chk761
      · exact chk762
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk766 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [3]) 9 3 ((((33 - width false 3) - width false 3) - width false 3) - width false 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk767 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [4]) 9 4 ((((33 - width false 3) - width false 3) - width false 3) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk768 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [5]) 9 5 ((((33 - width false 3) - width false 3) - width false 3) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk769 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [6]) 9 6 ((((33 - width false 3) - width false 3) - width false 3) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk770 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [7]) 9 7 ((((33 - width false 3) - width false 3) - width false 3) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk771 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [8]) 9 8 ((((33 - width false 3) - width false 3) - width false 3) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk772 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [10]) 9 10 ((((33 - width false 3) - width false 3) - width false 3) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk773 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [11]) 9 11 ((((33 - width false 3) - width false 3) - width false 3) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk774 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [12]) 9 12 ((((33 - width false 3) - width false 3) - width false 3) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk775 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [13]) 9 13 ((((33 - width false 3) - width false 3) - width false 3) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk776 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [14]) 9 14 ((((33 - width false 3) - width false 3) - width false 3) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk777 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [15]) 9 15 ((((33 - width false 3) - width false 3) - width false 3) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk778 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [16]) 9 16 ((((33 - width false 3) - width false 3) - width false 3) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk765 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [3]) 10 3 (((33 - width false 3) - width false 3) - width false 3) = true :=
  checkFrom_split false ((([] ++ [3]) ++ [3]) ++ [3]) 9 3 (((33 - width false 3) - width false 3) - width false 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk766
      · exact chk767
      · exact chk768
      · exact chk769
      · exact chk770
      · exact chk771
      · exact absurd h3 (by decide)
      · exact chk772
      · exact chk773
      · exact chk774
      · exact chk775
      · exact chk776
      · exact chk777
      · exact chk778
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk779 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [4]) 10 4 (((33 - width false 3) - width false 3) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk780 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [5]) 10 5 (((33 - width false 3) - width false 3) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk781 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [6]) 10 6 (((33 - width false 3) - width false 3) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk782 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [7]) 10 7 (((33 - width false 3) - width false 3) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk783 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [8]) 10 8 (((33 - width false 3) - width false 3) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk784 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [9]) 10 9 (((33 - width false 3) - width false 3) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk785 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [10]) 10 10 (((33 - width false 3) - width false 3) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk786 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [11]) 10 11 (((33 - width false 3) - width false 3) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk787 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [12]) 10 12 (((33 - width false 3) - width false 3) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk788 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [13]) 10 13 (((33 - width false 3) - width false 3) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk789 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [14]) 10 14 (((33 - width false 3) - width false 3) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk790 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [15]) 10 15 (((33 - width false 3) - width false 3) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk791 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [16]) 10 16 (((33 - width false 3) - width false 3) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk764 : checkFrom false (([] ++ [3]) ++ [3]) 11 3 ((33 - width false 3) - width false 3) = true :=
  checkFrom_split false (([] ++ [3]) ++ [3]) 10 3 ((33 - width false 3) - width false 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk765
      · exact chk779
      · exact chk780
      · exact chk781
      · exact chk782
      · exact chk783
      · exact chk784
      · exact chk785
      · exact chk786
      · exact chk787
      · exact chk788
      · exact chk789
      · exact chk790
      · exact chk791
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk792 : checkFrom false (([] ++ [3]) ++ [4]) 11 4 ((33 - width false 3) - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk793 : checkFrom false (([] ++ [3]) ++ [5]) 11 5 ((33 - width false 3) - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk794 : checkFrom false (([] ++ [3]) ++ [6]) 11 6 ((33 - width false 3) - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk795 : checkFrom false (([] ++ [3]) ++ [7]) 11 7 ((33 - width false 3) - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk796 : checkFrom false (([] ++ [3]) ++ [8]) 11 8 ((33 - width false 3) - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk797 : checkFrom false (([] ++ [3]) ++ [9]) 11 9 ((33 - width false 3) - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk798 : checkFrom false (([] ++ [3]) ++ [10]) 11 10 ((33 - width false 3) - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk799 : checkFrom false (([] ++ [3]) ++ [11]) 11 11 ((33 - width false 3) - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk800 : checkFrom false (([] ++ [3]) ++ [12]) 11 12 ((33 - width false 3) - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk801 : checkFrom false (([] ++ [3]) ++ [13]) 11 13 ((33 - width false 3) - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk802 : checkFrom false (([] ++ [3]) ++ [14]) 11 14 ((33 - width false 3) - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk803 : checkFrom false (([] ++ [3]) ++ [15]) 11 15 ((33 - width false 3) - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk804 : checkFrom false (([] ++ [3]) ++ [16]) 11 16 ((33 - width false 3) - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk763 : checkFrom false ([] ++ [3]) 12 3 (33 - width false 3) = true :=
  checkFrom_split false ([] ++ [3]) 11 3 (33 - width false 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk764
      · exact chk792
      · exact chk793
      · exact chk794
      · exact chk795
      · exact chk796
      · exact chk797
      · exact chk798
      · exact chk799
      · exact chk800
      · exact chk801
      · exact chk802
      · exact chk803
      · exact chk804
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk805 : checkFrom false ([] ++ [4]) 12 4 (33 - width false 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk806 : checkFrom false ([] ++ [5]) 12 5 (33 - width false 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk807 : checkFrom false ([] ++ [6]) 12 6 (33 - width false 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk808 : checkFrom false ([] ++ [7]) 12 7 (33 - width false 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk809 : checkFrom false ([] ++ [8]) 12 8 (33 - width false 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk810 : checkFrom false ([] ++ [9]) 12 9 (33 - width false 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk811 : checkFrom false ([] ++ [10]) 12 10 (33 - width false 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk812 : checkFrom false ([] ++ [11]) 12 11 (33 - width false 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk813 : checkFrom false ([] ++ [12]) 12 12 (33 - width false 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk814 : checkFrom false ([] ++ [13]) 12 13 (33 - width false 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk815 : checkFrom false ([] ++ [14]) 12 14 (33 - width false 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk816 : checkFrom false ([] ++ [15]) 12 15 (33 - width false 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk817 : checkFrom false ([] ++ [16]) 12 16 (33 - width false 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1 : checkFrom false [] 13 0 33 = true :=
  checkFrom_split false [] 12 0 33 (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk2
      · exact chk590
      · exact chk663
      · exact chk763
      · exact chk805
      · exact chk806
      · exact chk807
      · exact chk808
      · exact chk809
      · exact chk810
      · exact chk811
      · exact chk812
      · exact chk813
      · exact chk814
      · exact chk815
      · exact chk816
      · exact chk817
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk821 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [0]) 10 0 (((33 - width true 0) - width true 0) - width true 0) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk822 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [1]) 10 1 (((33 - width true 0) - width true 0) - width true 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk823 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [2]) 10 2 (((33 - width true 0) - width true 0) - width true 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk824 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [3]) 10 3 (((33 - width true 0) - width true 0) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk825 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [4]) 10 4 (((33 - width true 0) - width true 0) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk826 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [5]) 10 5 (((33 - width true 0) - width true 0) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk827 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [6]) 10 6 (((33 - width true 0) - width true 0) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk828 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [7]) 10 7 (((33 - width true 0) - width true 0) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk829 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [9]) 10 9 (((33 - width true 0) - width true 0) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk830 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [11]) 10 11 (((33 - width true 0) - width true 0) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk831 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [12]) 10 12 (((33 - width true 0) - width true 0) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk832 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [13]) 10 13 (((33 - width true 0) - width true 0) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk833 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [14]) 10 14 (((33 - width true 0) - width true 0) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk834 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [15]) 10 15 (((33 - width true 0) - width true 0) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk835 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [16]) 10 16 (((33 - width true 0) - width true 0) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk820 : checkFrom true (([] ++ [0]) ++ [0]) 11 0 ((33 - width true 0) - width true 0) = true :=
  checkFrom_split true (([] ++ [0]) ++ [0]) 10 0 ((33 - width true 0) - width true 0) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk821
      · exact chk822
      · exact chk823
      · exact chk824
      · exact chk825
      · exact chk826
      · exact chk827
      · exact chk828
      · exact absurd h3 (by decide)
      · exact chk829
      · exact absurd h3 (by decide)
      · exact chk830
      · exact chk831
      · exact chk832
      · exact chk833
      · exact chk834
      · exact chk835
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk839 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) 8 1 (((((33 - width true 0) - width true 1) - width true 1) - width true 1) - width true 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk840 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) 8 2 (((((33 - width true 0) - width true 1) - width true 1) - width true 1) - width true 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk841 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) 8 3 (((((33 - width true 0) - width true 1) - width true 1) - width true 1) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk842 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [1]) ++ [4]) 8 4 (((((33 - width true 0) - width true 1) - width true 1) - width true 1) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk843 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [1]) ++ [5]) 8 5 (((((33 - width true 0) - width true 1) - width true 1) - width true 1) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk844 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) 8 6 (((((33 - width true 0) - width true 1) - width true 1) - width true 1) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk845 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [1]) ++ [7]) 8 7 (((((33 - width true 0) - width true 1) - width true 1) - width true 1) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk846 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [1]) ++ [9]) 8 9 (((((33 - width true 0) - width true 1) - width true 1) - width true 1) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk847 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [1]) ++ [11]) 8 11 (((((33 - width true 0) - width true 1) - width true 1) - width true 1) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk848 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [1]) ++ [12]) 8 12 (((((33 - width true 0) - width true 1) - width true 1) - width true 1) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk849 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [1]) ++ [13]) 8 13 (((((33 - width true 0) - width true 1) - width true 1) - width true 1) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk850 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [1]) ++ [14]) 8 14 (((((33 - width true 0) - width true 1) - width true 1) - width true 1) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk851 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [1]) ++ [15]) 8 15 (((((33 - width true 0) - width true 1) - width true 1) - width true 1) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk852 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [1]) ++ [16]) 8 16 (((((33 - width true 0) - width true 1) - width true 1) - width true 1) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk838 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [1]) 9 1 ((((33 - width true 0) - width true 1) - width true 1) - width true 1) = true :=
  checkFrom_split true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [1]) 8 1 ((((33 - width true 0) - width true 1) - width true 1) - width true 1) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk839
      · exact chk840
      · exact chk841
      · exact chk842
      · exact chk843
      · exact chk844
      · exact chk845
      · exact absurd h3 (by decide)
      · exact chk846
      · exact absurd h3 (by decide)
      · exact chk847
      · exact chk848
      · exact chk849
      · exact chk850
      · exact chk851
      · exact chk852
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk853 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [2]) 9 2 ((((33 - width true 0) - width true 1) - width true 1) - width true 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk854 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [3]) 9 3 ((((33 - width true 0) - width true 1) - width true 1) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk855 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [4]) 9 4 ((((33 - width true 0) - width true 1) - width true 1) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk856 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [5]) 9 5 ((((33 - width true 0) - width true 1) - width true 1) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk857 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [6]) 9 6 ((((33 - width true 0) - width true 1) - width true 1) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk858 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [7]) 9 7 ((((33 - width true 0) - width true 1) - width true 1) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk859 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [8]) 9 8 ((((33 - width true 0) - width true 1) - width true 1) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk860 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [9]) 9 9 ((((33 - width true 0) - width true 1) - width true 1) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk861 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [10]) 9 10 ((((33 - width true 0) - width true 1) - width true 1) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk862 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [11]) 9 11 ((((33 - width true 0) - width true 1) - width true 1) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk863 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [12]) 9 12 ((((33 - width true 0) - width true 1) - width true 1) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk864 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [13]) 9 13 ((((33 - width true 0) - width true 1) - width true 1) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk865 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [14]) 9 14 ((((33 - width true 0) - width true 1) - width true 1) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk866 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [15]) 9 15 ((((33 - width true 0) - width true 1) - width true 1) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk867 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [16]) 9 16 ((((33 - width true 0) - width true 1) - width true 1) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk837 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [1]) 10 1 (((33 - width true 0) - width true 1) - width true 1) = true :=
  checkFrom_split true ((([] ++ [0]) ++ [1]) ++ [1]) 9 1 (((33 - width true 0) - width true 1) - width true 1) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk838
      · exact chk853
      · exact chk854
      · exact chk855
      · exact chk856
      · exact chk857
      · exact chk858
      · exact chk859
      · exact chk860
      · exact chk861
      · exact chk862
      · exact chk863
      · exact chk864
      · exact chk865
      · exact chk866
      · exact chk867
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk869 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [2]) 9 2 ((((33 - width true 0) - width true 1) - width true 2) - width true 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk870 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [3]) 9 3 ((((33 - width true 0) - width true 1) - width true 2) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk871 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [4]) 9 4 ((((33 - width true 0) - width true 1) - width true 2) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk872 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [5]) 9 5 ((((33 - width true 0) - width true 1) - width true 2) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk873 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [6]) 9 6 ((((33 - width true 0) - width true 1) - width true 2) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk874 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [7]) 9 7 ((((33 - width true 0) - width true 1) - width true 2) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk875 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [9]) 9 9 ((((33 - width true 0) - width true 1) - width true 2) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk876 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [11]) 9 11 ((((33 - width true 0) - width true 1) - width true 2) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk877 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [12]) 9 12 ((((33 - width true 0) - width true 1) - width true 2) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk878 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [13]) 9 13 ((((33 - width true 0) - width true 1) - width true 2) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk879 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [14]) 9 14 ((((33 - width true 0) - width true 1) - width true 2) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk880 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [15]) 9 15 ((((33 - width true 0) - width true 1) - width true 2) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk881 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [16]) 9 16 ((((33 - width true 0) - width true 1) - width true 2) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk868 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [2]) 10 2 (((33 - width true 0) - width true 1) - width true 2) = true :=
  checkFrom_split true ((([] ++ [0]) ++ [1]) ++ [2]) 9 2 (((33 - width true 0) - width true 1) - width true 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk869
      · exact chk870
      · exact chk871
      · exact chk872
      · exact chk873
      · exact chk874
      · exact absurd h3 (by decide)
      · exact chk875
      · exact absurd h3 (by decide)
      · exact chk876
      · exact chk877
      · exact chk878
      · exact chk879
      · exact chk880
      · exact chk881
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk883 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [3]) ++ [3]) 9 3 ((((33 - width true 0) - width true 1) - width true 3) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk884 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [3]) ++ [4]) 9 4 ((((33 - width true 0) - width true 1) - width true 3) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk885 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [3]) ++ [5]) 9 5 ((((33 - width true 0) - width true 1) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk886 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [3]) ++ [6]) 9 6 ((((33 - width true 0) - width true 1) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk887 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [3]) ++ [7]) 9 7 ((((33 - width true 0) - width true 1) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk888 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [3]) ++ [9]) 9 9 ((((33 - width true 0) - width true 1) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk889 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [3]) ++ [10]) 9 10 ((((33 - width true 0) - width true 1) - width true 3) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk890 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [3]) ++ [11]) 9 11 ((((33 - width true 0) - width true 1) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk891 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [3]) ++ [12]) 9 12 ((((33 - width true 0) - width true 1) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk892 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [3]) ++ [13]) 9 13 ((((33 - width true 0) - width true 1) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk893 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [3]) ++ [14]) 9 14 ((((33 - width true 0) - width true 1) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk894 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [3]) ++ [15]) 9 15 ((((33 - width true 0) - width true 1) - width true 3) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk895 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [3]) ++ [16]) 9 16 ((((33 - width true 0) - width true 1) - width true 3) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk882 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [3]) 10 3 (((33 - width true 0) - width true 1) - width true 3) = true :=
  checkFrom_split true ((([] ++ [0]) ++ [1]) ++ [3]) 9 3 (((33 - width true 0) - width true 1) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk883
      · exact chk884
      · exact chk885
      · exact chk886
      · exact chk887
      · exact absurd h3 (by decide)
      · exact chk888
      · exact chk889
      · exact chk890
      · exact chk891
      · exact chk892
      · exact chk893
      · exact chk894
      · exact chk895
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk896 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [4]) 10 4 (((33 - width true 0) - width true 1) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk897 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [5]) 10 5 (((33 - width true 0) - width true 1) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk898 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [6]) 10 6 (((33 - width true 0) - width true 1) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk899 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [7]) 10 7 (((33 - width true 0) - width true 1) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk900 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [8]) 10 8 (((33 - width true 0) - width true 1) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk901 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [9]) 10 9 (((33 - width true 0) - width true 1) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk902 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [10]) 10 10 (((33 - width true 0) - width true 1) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk903 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [11]) 10 11 (((33 - width true 0) - width true 1) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk904 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [12]) 10 12 (((33 - width true 0) - width true 1) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk905 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [13]) 10 13 (((33 - width true 0) - width true 1) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk906 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [14]) 10 14 (((33 - width true 0) - width true 1) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk907 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [15]) 10 15 (((33 - width true 0) - width true 1) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk908 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [16]) 10 16 (((33 - width true 0) - width true 1) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk836 : checkFrom true (([] ++ [0]) ++ [1]) 11 1 ((33 - width true 0) - width true 1) = true :=
  checkFrom_split true (([] ++ [0]) ++ [1]) 10 1 ((33 - width true 0) - width true 1) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk837
      · exact chk868
      · exact chk882
      · exact chk896
      · exact chk897
      · exact chk898
      · exact chk899
      · exact chk900
      · exact chk901
      · exact chk902
      · exact chk903
      · exact chk904
      · exact chk905
      · exact chk906
      · exact chk907
      · exact chk908
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk910 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [2]) 10 2 (((33 - width true 0) - width true 2) - width true 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk911 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [3]) 10 3 (((33 - width true 0) - width true 2) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk912 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [4]) 10 4 (((33 - width true 0) - width true 2) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk913 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [5]) 10 5 (((33 - width true 0) - width true 2) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk914 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [6]) 10 6 (((33 - width true 0) - width true 2) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk915 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [7]) 10 7 (((33 - width true 0) - width true 2) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk916 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [8]) 10 8 (((33 - width true 0) - width true 2) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk917 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [9]) 10 9 (((33 - width true 0) - width true 2) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk918 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [10]) 10 10 (((33 - width true 0) - width true 2) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk919 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [11]) 10 11 (((33 - width true 0) - width true 2) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk920 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [12]) 10 12 (((33 - width true 0) - width true 2) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk921 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [13]) 10 13 (((33 - width true 0) - width true 2) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk922 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [14]) 10 14 (((33 - width true 0) - width true 2) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk923 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [15]) 10 15 (((33 - width true 0) - width true 2) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk924 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [16]) 10 16 (((33 - width true 0) - width true 2) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk909 : checkFrom true (([] ++ [0]) ++ [2]) 11 2 ((33 - width true 0) - width true 2) = true :=
  checkFrom_split true (([] ++ [0]) ++ [2]) 10 2 ((33 - width true 0) - width true 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk910
      · exact chk911
      · exact chk912
      · exact chk913
      · exact chk914
      · exact chk915
      · exact chk916
      · exact chk917
      · exact chk918
      · exact chk919
      · exact chk920
      · exact chk921
      · exact chk922
      · exact chk923
      · exact chk924
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk926 : checkFrom true ((([] ++ [0]) ++ [3]) ++ [3]) 10 3 (((33 - width true 0) - width true 3) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk927 : checkFrom true ((([] ++ [0]) ++ [3]) ++ [4]) 10 4 (((33 - width true 0) - width true 3) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk928 : checkFrom true ((([] ++ [0]) ++ [3]) ++ [5]) 10 5 (((33 - width true 0) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk929 : checkFrom true ((([] ++ [0]) ++ [3]) ++ [6]) 10 6 (((33 - width true 0) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk930 : checkFrom true ((([] ++ [0]) ++ [3]) ++ [7]) 10 7 (((33 - width true 0) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk931 : checkFrom true ((([] ++ [0]) ++ [3]) ++ [8]) 10 8 (((33 - width true 0) - width true 3) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk932 : checkFrom true ((([] ++ [0]) ++ [3]) ++ [9]) 10 9 (((33 - width true 0) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk933 : checkFrom true ((([] ++ [0]) ++ [3]) ++ [10]) 10 10 (((33 - width true 0) - width true 3) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk934 : checkFrom true ((([] ++ [0]) ++ [3]) ++ [11]) 10 11 (((33 - width true 0) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk935 : checkFrom true ((([] ++ [0]) ++ [3]) ++ [12]) 10 12 (((33 - width true 0) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk936 : checkFrom true ((([] ++ [0]) ++ [3]) ++ [13]) 10 13 (((33 - width true 0) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk937 : checkFrom true ((([] ++ [0]) ++ [3]) ++ [14]) 10 14 (((33 - width true 0) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk938 : checkFrom true ((([] ++ [0]) ++ [3]) ++ [15]) 10 15 (((33 - width true 0) - width true 3) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk939 : checkFrom true ((([] ++ [0]) ++ [3]) ++ [16]) 10 16 (((33 - width true 0) - width true 3) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk925 : checkFrom true (([] ++ [0]) ++ [3]) 11 3 ((33 - width true 0) - width true 3) = true :=
  checkFrom_split true (([] ++ [0]) ++ [3]) 10 3 ((33 - width true 0) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk926
      · exact chk927
      · exact chk928
      · exact chk929
      · exact chk930
      · exact chk931
      · exact chk932
      · exact chk933
      · exact chk934
      · exact chk935
      · exact chk936
      · exact chk937
      · exact chk938
      · exact chk939
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk940 : checkFrom true (([] ++ [0]) ++ [4]) 11 4 ((33 - width true 0) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk941 : checkFrom true (([] ++ [0]) ++ [5]) 11 5 ((33 - width true 0) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk942 : checkFrom true (([] ++ [0]) ++ [6]) 11 6 ((33 - width true 0) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk943 : checkFrom true (([] ++ [0]) ++ [7]) 11 7 ((33 - width true 0) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk944 : checkFrom true (([] ++ [0]) ++ [8]) 11 8 ((33 - width true 0) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk945 : checkFrom true (([] ++ [0]) ++ [9]) 11 9 ((33 - width true 0) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk946 : checkFrom true (([] ++ [0]) ++ [10]) 11 10 ((33 - width true 0) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk947 : checkFrom true (([] ++ [0]) ++ [11]) 11 11 ((33 - width true 0) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk948 : checkFrom true (([] ++ [0]) ++ [12]) 11 12 ((33 - width true 0) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk949 : checkFrom true (([] ++ [0]) ++ [13]) 11 13 ((33 - width true 0) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk950 : checkFrom true (([] ++ [0]) ++ [14]) 11 14 ((33 - width true 0) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk951 : checkFrom true (([] ++ [0]) ++ [15]) 11 15 ((33 - width true 0) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk952 : checkFrom true (([] ++ [0]) ++ [16]) 11 16 ((33 - width true 0) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk819 : checkFrom true ([] ++ [0]) 12 0 (33 - width true 0) = true :=
  checkFrom_split true ([] ++ [0]) 11 0 (33 - width true 0) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk820
      · exact chk836
      · exact chk909
      · exact chk925
      · exact chk940
      · exact chk941
      · exact chk942
      · exact chk943
      · exact chk944
      · exact chk945
      · exact chk946
      · exact chk947
      · exact chk948
      · exact chk949
      · exact chk950
      · exact chk951
      · exact chk952
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk959 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) 6 1 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk960 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) 6 2 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk961 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) 6 3 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk962 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [5]) 6 5 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk964 : checkFrom true (((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) ++ [7]) 5 7 ((((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk965 : checkFrom true (((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) ++ [9]) 5 9 ((((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk966 : checkFrom true (((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) ++ [13]) 5 13 ((((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk967 : checkFrom true (((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) ++ [14]) 5 14 ((((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk963 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) 6 6 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) = true :=
  checkFrom_split true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) 5 6 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd h3 (by decide)
      · exact chk964
      · exact absurd h3 (by decide)
      · exact chk965
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact chk966
      · exact chk967
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk968 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [7]) 6 7 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk969 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [9]) 6 9 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk970 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [11]) 6 11 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk971 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [12]) 6 12 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk972 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [13]) 6 13 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk973 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [14]) 6 14 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk974 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [15]) 6 15 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk975 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [16]) 6 16 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk958 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) 7 1 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) = true :=
  checkFrom_split true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) 6 1 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk959
      · exact chk960
      · exact chk961
      · exact absurd h3 (by decide)
      · exact chk962
      · exact chk963
      · exact chk968
      · exact absurd h3 (by decide)
      · exact chk969
      · exact absurd h3 (by decide)
      · exact chk970
      · exact chk971
      · exact chk972
      · exact chk973
      · exact chk974
      · exact chk975
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk977 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [3]) 6 3 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk978 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [6]) 6 6 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk979 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [7]) 6 7 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk980 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [9]) 6 9 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk981 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [12]) 6 12 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk982 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [13]) 6 13 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk983 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [14]) 6 14 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk984 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [16]) 6 16 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk976 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) 7 2 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) = true :=
  checkFrom_split true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) 6 2 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd h3 (by decide)
      · exact chk977
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact chk978
      · exact chk979
      · exact absurd h3 (by decide)
      · exact chk980
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact chk981
      · exact chk982
      · exact chk983
      · exact absurd h3 (by decide)
      · exact chk984
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk986 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [3]) 6 3 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk987 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [6]) 6 6 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk988 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [7]) 6 7 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk989 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [9]) 6 9 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk990 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [12]) 6 12 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk991 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [13]) 6 13 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk992 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [14]) 6 14 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk993 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [15]) 6 15 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk994 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [16]) 6 16 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk985 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) 7 3 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) = true :=
  checkFrom_split true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) 6 3 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk986
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact chk987
      · exact chk988
      · exact absurd h3 (by decide)
      · exact chk989
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact chk990
      · exact chk991
      · exact chk992
      · exact chk993
      · exact chk994
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk995 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [4]) 7 4 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk996 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [5]) 7 5 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk998 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) ++ [6]) 6 6 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk999 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) ++ [7]) 6 7 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1000 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) ++ [9]) 6 9 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1001 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) ++ [12]) 6 12 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1002 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) ++ [13]) 6 13 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1003 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) ++ [14]) 6 14 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1004 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) ++ [15]) 6 15 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1005 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) ++ [16]) 6 16 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk997 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) 7 6 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) = true :=
  checkFrom_split true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) 6 6 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk998
      · exact chk999
      · exact absurd h3 (by decide)
      · exact chk1000
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact chk1001
      · exact chk1002
      · exact chk1003
      · exact chk1004
      · exact chk1005
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1007 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [7]) ++ [7]) 6 7 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 7) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1008 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [7]) ++ [9]) 6 9 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 7) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1009 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [7]) ++ [11]) 6 11 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 7) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1010 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [7]) ++ [12]) 6 12 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 7) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1011 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [7]) ++ [13]) 6 13 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 7) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1012 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [7]) ++ [14]) 6 14 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 7) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1013 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [7]) ++ [15]) 6 15 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 7) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1014 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [7]) ++ [16]) 6 16 (((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 7) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1006 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [7]) 7 7 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 7) = true :=
  checkFrom_split true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [7]) 6 7 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 7) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1007
      · exact absurd h3 (by decide)
      · exact chk1008
      · exact absurd h3 (by decide)
      · exact chk1009
      · exact chk1010
      · exact chk1011
      · exact chk1012
      · exact chk1013
      · exact chk1014
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1015 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [8]) 7 8 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1016 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [9]) 7 9 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1017 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [10]) 7 10 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1018 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [11]) 7 11 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1019 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [12]) 7 12 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1020 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [13]) 7 13 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1021 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [14]) 7 14 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1022 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [15]) 7 15 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1023 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [16]) 7 16 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk957 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) 8 1 (((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) = true :=
  checkFrom_split true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) 7 1 (((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk958
      · exact chk976
      · exact chk985
      · exact chk995
      · exact chk996
      · exact chk997
      · exact chk1006
      · exact chk1015
      · exact chk1016
      · exact chk1017
      · exact chk1018
      · exact chk1019
      · exact chk1020
      · exact chk1021
      · exact chk1022
      · exact chk1023
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1025 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) 7 2 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1026 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [3]) 7 3 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1027 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [4]) 7 4 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1028 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [5]) 7 5 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1029 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [6]) 7 6 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1030 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [7]) 7 7 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1031 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [9]) 7 9 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1032 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [11]) 7 11 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1033 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [12]) 7 12 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1034 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [13]) 7 13 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1035 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [14]) 7 14 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1036 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [15]) 7 15 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1037 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [16]) 7 16 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1024 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) 8 2 (((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) = true :=
  checkFrom_split true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) 7 2 (((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1025
      · exact chk1026
      · exact chk1027
      · exact chk1028
      · exact chk1029
      · exact chk1030
      · exact absurd h3 (by decide)
      · exact chk1031
      · exact absurd h3 (by decide)
      · exact chk1032
      · exact chk1033
      · exact chk1034
      · exact chk1035
      · exact chk1036
      · exact chk1037
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1039 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [3]) 7 3 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1040 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [4]) 7 4 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1041 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [5]) 7 5 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1042 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [6]) 7 6 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1043 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [7]) 7 7 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1044 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [9]) 7 9 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1045 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [11]) 7 11 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1046 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [12]) 7 12 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1047 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [13]) 7 13 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1048 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [14]) 7 14 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1049 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [15]) 7 15 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1050 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [16]) 7 16 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1038 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) 8 3 (((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) = true :=
  checkFrom_split true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) 7 3 (((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1039
      · exact chk1040
      · exact chk1041
      · exact chk1042
      · exact chk1043
      · exact absurd h3 (by decide)
      · exact chk1044
      · exact absurd h3 (by decide)
      · exact chk1045
      · exact chk1046
      · exact chk1047
      · exact chk1048
      · exact chk1049
      · exact chk1050
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1051 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [4]) 8 4 (((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1053 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [5]) ++ [5]) 7 5 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 5) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1054 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [5]) ++ [6]) 7 6 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 5) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1055 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [5]) ++ [7]) 7 7 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 5) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1056 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [5]) ++ [9]) 7 9 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 5) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1057 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [5]) ++ [11]) 7 11 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 5) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1058 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [5]) ++ [12]) 7 12 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 5) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1059 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [5]) ++ [13]) 7 13 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 5) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1060 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [5]) ++ [14]) 7 14 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 5) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1061 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [5]) ++ [15]) 7 15 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 5) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1062 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [5]) ++ [16]) 7 16 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 5) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1052 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [5]) 8 5 (((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 5) = true :=
  checkFrom_split true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [5]) 7 5 (((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 5) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1053
      · exact chk1054
      · exact chk1055
      · exact absurd h3 (by decide)
      · exact chk1056
      · exact absurd h3 (by decide)
      · exact chk1057
      · exact chk1058
      · exact chk1059
      · exact chk1060
      · exact chk1061
      · exact chk1062
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1064 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) ++ [6]) 7 6 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1065 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) ++ [7]) 7 7 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1066 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) ++ [9]) 7 9 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1067 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) ++ [10]) 7 10 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1068 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) ++ [11]) 7 11 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1069 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) ++ [12]) 7 12 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1070 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) ++ [13]) 7 13 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1071 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) ++ [14]) 7 14 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1072 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) ++ [15]) 7 15 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1073 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) ++ [16]) 7 16 ((((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1063 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) 8 6 (((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) = true :=
  checkFrom_split true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) 7 6 (((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1064
      · exact chk1065
      · exact absurd h3 (by decide)
      · exact chk1066
      · exact chk1067
      · exact chk1068
      · exact chk1069
      · exact chk1070
      · exact chk1071
      · exact chk1072
      · exact chk1073
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1074 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [7]) 8 7 (((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1075 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [8]) 8 8 (((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1076 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [9]) 8 9 (((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1077 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [10]) 8 10 (((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1078 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [11]) 8 11 (((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1079 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [12]) 8 12 (((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1080 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [13]) 8 13 (((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1081 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [14]) 8 14 (((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1082 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [15]) 8 15 (((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1083 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [16]) 8 16 (((((33 - width true 1) - width true 1) - width true 1) - width true 1) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk956 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) 9 1 ((((33 - width true 1) - width true 1) - width true 1) - width true 1) = true :=
  checkFrom_split true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) 8 1 ((((33 - width true 1) - width true 1) - width true 1) - width true 1) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk957
      · exact chk1024
      · exact chk1038
      · exact chk1051
      · exact chk1052
      · exact chk1063
      · exact chk1074
      · exact chk1075
      · exact chk1076
      · exact chk1077
      · exact chk1078
      · exact chk1079
      · exact chk1080
      · exact chk1081
      · exact chk1082
      · exact chk1083
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1086 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [2]) 7 2 ((((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1087 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [3]) 7 3 ((((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1088 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [6]) 7 6 ((((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1089 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [7]) 7 7 ((((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1090 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [9]) 7 9 ((((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1091 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [12]) 7 12 ((((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1092 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [13]) 7 13 ((((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1093 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [14]) 7 14 ((((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1094 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [15]) 7 15 ((((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1095 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [16]) 7 16 ((((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1085 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) 8 2 (((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) = true :=
  checkFrom_split true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) 7 2 (((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1086
      · exact chk1087
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact chk1088
      · exact chk1089
      · exact absurd h3 (by decide)
      · exact chk1090
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact chk1091
      · exact chk1092
      · exact chk1093
      · exact chk1094
      · exact chk1095
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1097 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [3]) 7 3 ((((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 3) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1098 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [5]) 7 5 ((((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1099 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [6]) 7 6 ((((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1100 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [7]) 7 7 ((((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1101 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [9]) 7 9 ((((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1102 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [12]) 7 12 ((((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1103 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [13]) 7 13 ((((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1104 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [14]) 7 14 ((((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1105 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [15]) 7 15 ((((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 3) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1106 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [16]) 7 16 ((((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 3) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1096 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [3]) 8 3 (((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 3) = true :=
  checkFrom_split true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [3]) 7 3 (((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1097
      · exact absurd h3 (by decide)
      · exact chk1098
      · exact chk1099
      · exact chk1100
      · exact absurd h3 (by decide)
      · exact chk1101
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact chk1102
      · exact chk1103
      · exact chk1104
      · exact chk1105
      · exact chk1106
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1107 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [4]) 8 4 (((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1108 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [5]) 8 5 (((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1109 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [6]) 8 6 (((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1110 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [7]) 8 7 (((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1111 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [8]) 8 8 (((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1112 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [9]) 8 9 (((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1113 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [10]) 8 10 (((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1114 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [11]) 8 11 (((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1115 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [12]) 8 12 (((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1116 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [13]) 8 13 (((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1117 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [14]) 8 14 (((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1118 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [15]) 8 15 (((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1119 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [16]) 8 16 (((((33 - width true 1) - width true 1) - width true 1) - width true 2) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1084 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) 9 2 ((((33 - width true 1) - width true 1) - width true 1) - width true 2) = true :=
  checkFrom_split true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) 8 2 ((((33 - width true 1) - width true 1) - width true 1) - width true 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1085
      · exact chk1096
      · exact chk1107
      · exact chk1108
      · exact chk1109
      · exact chk1110
      · exact chk1111
      · exact chk1112
      · exact chk1113
      · exact chk1114
      · exact chk1115
      · exact chk1116
      · exact chk1117
      · exact chk1118
      · exact chk1119
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1122 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [3]) 7 3 ((((((33 - width true 1) - width true 1) - width true 1) - width true 3) - width true 3) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1123 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [5]) 7 5 ((((((33 - width true 1) - width true 1) - width true 1) - width true 3) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1124 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [6]) 7 6 ((((((33 - width true 1) - width true 1) - width true 1) - width true 3) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1125 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [7]) 7 7 ((((((33 - width true 1) - width true 1) - width true 1) - width true 3) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1126 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [9]) 7 9 ((((((33 - width true 1) - width true 1) - width true 1) - width true 3) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1127 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [11]) 7 11 ((((((33 - width true 1) - width true 1) - width true 1) - width true 3) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1128 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [12]) 7 12 ((((((33 - width true 1) - width true 1) - width true 1) - width true 3) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1129 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [13]) 7 13 ((((((33 - width true 1) - width true 1) - width true 1) - width true 3) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1130 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [14]) 7 14 ((((((33 - width true 1) - width true 1) - width true 1) - width true 3) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1131 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [15]) 7 15 ((((((33 - width true 1) - width true 1) - width true 1) - width true 3) - width true 3) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1132 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [16]) 7 16 ((((((33 - width true 1) - width true 1) - width true 1) - width true 3) - width true 3) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1121 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [3]) 8 3 (((((33 - width true 1) - width true 1) - width true 1) - width true 3) - width true 3) = true :=
  checkFrom_split true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [3]) 7 3 (((((33 - width true 1) - width true 1) - width true 1) - width true 3) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1122
      · exact absurd h3 (by decide)
      · exact chk1123
      · exact chk1124
      · exact chk1125
      · exact absurd h3 (by decide)
      · exact chk1126
      · exact absurd h3 (by decide)
      · exact chk1127
      · exact chk1128
      · exact chk1129
      · exact chk1130
      · exact chk1131
      · exact chk1132
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1133 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [4]) 8 4 (((((33 - width true 1) - width true 1) - width true 1) - width true 3) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1134 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [5]) 8 5 (((((33 - width true 1) - width true 1) - width true 1) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1135 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [6]) 8 6 (((((33 - width true 1) - width true 1) - width true 1) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1136 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [7]) 8 7 (((((33 - width true 1) - width true 1) - width true 1) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1137 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [8]) 8 8 (((((33 - width true 1) - width true 1) - width true 1) - width true 3) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1138 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [9]) 8 9 (((((33 - width true 1) - width true 1) - width true 1) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1139 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [10]) 8 10 (((((33 - width true 1) - width true 1) - width true 1) - width true 3) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1140 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [11]) 8 11 (((((33 - width true 1) - width true 1) - width true 1) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1141 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [12]) 8 12 (((((33 - width true 1) - width true 1) - width true 1) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1142 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [13]) 8 13 (((((33 - width true 1) - width true 1) - width true 1) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1143 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [14]) 8 14 (((((33 - width true 1) - width true 1) - width true 1) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1144 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [15]) 8 15 (((((33 - width true 1) - width true 1) - width true 1) - width true 3) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1145 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [16]) 8 16 (((((33 - width true 1) - width true 1) - width true 1) - width true 3) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1120 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) 9 3 ((((33 - width true 1) - width true 1) - width true 1) - width true 3) = true :=
  checkFrom_split true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) 8 3 ((((33 - width true 1) - width true 1) - width true 1) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1121
      · exact chk1133
      · exact chk1134
      · exact chk1135
      · exact chk1136
      · exact chk1137
      · exact chk1138
      · exact chk1139
      · exact chk1140
      · exact chk1141
      · exact chk1142
      · exact chk1143
      · exact chk1144
      · exact chk1145
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1146 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [4]) 9 4 ((((33 - width true 1) - width true 1) - width true 1) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1147 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [5]) 9 5 ((((33 - width true 1) - width true 1) - width true 1) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1148 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [6]) 9 6 ((((33 - width true 1) - width true 1) - width true 1) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1149 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [7]) 9 7 ((((33 - width true 1) - width true 1) - width true 1) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1150 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [8]) 9 8 ((((33 - width true 1) - width true 1) - width true 1) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1151 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [9]) 9 9 ((((33 - width true 1) - width true 1) - width true 1) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1152 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [10]) 9 10 ((((33 - width true 1) - width true 1) - width true 1) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1153 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [11]) 9 11 ((((33 - width true 1) - width true 1) - width true 1) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1154 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [12]) 9 12 ((((33 - width true 1) - width true 1) - width true 1) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1155 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [13]) 9 13 ((((33 - width true 1) - width true 1) - width true 1) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1156 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [14]) 9 14 ((((33 - width true 1) - width true 1) - width true 1) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1157 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [15]) 9 15 ((((33 - width true 1) - width true 1) - width true 1) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1158 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [16]) 9 16 ((((33 - width true 1) - width true 1) - width true 1) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk955 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [1]) 10 1 (((33 - width true 1) - width true 1) - width true 1) = true :=
  checkFrom_split true ((([] ++ [1]) ++ [1]) ++ [1]) 9 1 (((33 - width true 1) - width true 1) - width true 1) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk956
      · exact chk1084
      · exact chk1120
      · exact chk1146
      · exact chk1147
      · exact chk1148
      · exact chk1149
      · exact chk1150
      · exact chk1151
      · exact chk1152
      · exact chk1153
      · exact chk1154
      · exact chk1155
      · exact chk1156
      · exact chk1157
      · exact chk1158
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1161 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [2]) 8 2 (((((33 - width true 1) - width true 1) - width true 2) - width true 2) - width true 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1162 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [3]) 8 3 (((((33 - width true 1) - width true 1) - width true 2) - width true 2) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1163 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [4]) 8 4 (((((33 - width true 1) - width true 1) - width true 2) - width true 2) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1164 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [5]) 8 5 (((((33 - width true 1) - width true 1) - width true 2) - width true 2) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1165 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [6]) 8 6 (((((33 - width true 1) - width true 1) - width true 2) - width true 2) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1166 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [7]) 8 7 (((((33 - width true 1) - width true 1) - width true 2) - width true 2) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1167 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [9]) 8 9 (((((33 - width true 1) - width true 1) - width true 2) - width true 2) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1168 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [11]) 8 11 (((((33 - width true 1) - width true 1) - width true 2) - width true 2) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1169 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [12]) 8 12 (((((33 - width true 1) - width true 1) - width true 2) - width true 2) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1170 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [13]) 8 13 (((((33 - width true 1) - width true 1) - width true 2) - width true 2) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1171 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [14]) 8 14 (((((33 - width true 1) - width true 1) - width true 2) - width true 2) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1172 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [15]) 8 15 (((((33 - width true 1) - width true 1) - width true 2) - width true 2) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1173 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [16]) 8 16 (((((33 - width true 1) - width true 1) - width true 2) - width true 2) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1160 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) 9 2 ((((33 - width true 1) - width true 1) - width true 2) - width true 2) = true :=
  checkFrom_split true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) 8 2 ((((33 - width true 1) - width true 1) - width true 2) - width true 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1161
      · exact chk1162
      · exact chk1163
      · exact chk1164
      · exact chk1165
      · exact chk1166
      · exact absurd h3 (by decide)
      · exact chk1167
      · exact absurd h3 (by decide)
      · exact chk1168
      · exact chk1169
      · exact chk1170
      · exact chk1171
      · exact chk1172
      · exact chk1173
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1175 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [3]) 8 3 (((((33 - width true 1) - width true 1) - width true 2) - width true 3) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1176 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [4]) 8 4 (((((33 - width true 1) - width true 1) - width true 2) - width true 3) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1177 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [5]) 8 5 (((((33 - width true 1) - width true 1) - width true 2) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1178 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [6]) 8 6 (((((33 - width true 1) - width true 1) - width true 2) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1179 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [7]) 8 7 (((((33 - width true 1) - width true 1) - width true 2) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1180 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [9]) 8 9 (((((33 - width true 1) - width true 1) - width true 2) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1181 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [10]) 8 10 (((((33 - width true 1) - width true 1) - width true 2) - width true 3) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1182 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [11]) 8 11 (((((33 - width true 1) - width true 1) - width true 2) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1183 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [12]) 8 12 (((((33 - width true 1) - width true 1) - width true 2) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1184 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [13]) 8 13 (((((33 - width true 1) - width true 1) - width true 2) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1185 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [14]) 8 14 (((((33 - width true 1) - width true 1) - width true 2) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1186 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [15]) 8 15 (((((33 - width true 1) - width true 1) - width true 2) - width true 3) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1187 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [16]) 8 16 (((((33 - width true 1) - width true 1) - width true 2) - width true 3) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1174 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) 9 3 ((((33 - width true 1) - width true 1) - width true 2) - width true 3) = true :=
  checkFrom_split true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) 8 3 ((((33 - width true 1) - width true 1) - width true 2) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1175
      · exact chk1176
      · exact chk1177
      · exact chk1178
      · exact chk1179
      · exact absurd h3 (by decide)
      · exact chk1180
      · exact chk1181
      · exact chk1182
      · exact chk1183
      · exact chk1184
      · exact chk1185
      · exact chk1186
      · exact chk1187
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1188 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [4]) 9 4 ((((33 - width true 1) - width true 1) - width true 2) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1189 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [5]) 9 5 ((((33 - width true 1) - width true 1) - width true 2) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1190 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [6]) 9 6 ((((33 - width true 1) - width true 1) - width true 2) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1191 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [7]) 9 7 ((((33 - width true 1) - width true 1) - width true 2) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1192 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [8]) 9 8 ((((33 - width true 1) - width true 1) - width true 2) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1193 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [9]) 9 9 ((((33 - width true 1) - width true 1) - width true 2) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1194 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [10]) 9 10 ((((33 - width true 1) - width true 1) - width true 2) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1195 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [11]) 9 11 ((((33 - width true 1) - width true 1) - width true 2) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1196 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [12]) 9 12 ((((33 - width true 1) - width true 1) - width true 2) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1197 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [13]) 9 13 ((((33 - width true 1) - width true 1) - width true 2) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1198 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [14]) 9 14 ((((33 - width true 1) - width true 1) - width true 2) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1199 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [15]) 9 15 ((((33 - width true 1) - width true 1) - width true 2) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1200 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [16]) 9 16 ((((33 - width true 1) - width true 1) - width true 2) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1159 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [2]) 10 2 (((33 - width true 1) - width true 1) - width true 2) = true :=
  checkFrom_split true ((([] ++ [1]) ++ [1]) ++ [2]) 9 2 (((33 - width true 1) - width true 1) - width true 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1160
      · exact chk1174
      · exact chk1188
      · exact chk1189
      · exact chk1190
      · exact chk1191
      · exact chk1192
      · exact chk1193
      · exact chk1194
      · exact chk1195
      · exact chk1196
      · exact chk1197
      · exact chk1198
      · exact chk1199
      · exact chk1200
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1204 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [3]) ++ [3]) 7 3 ((((((33 - width true 1) - width true 1) - width true 3) - width true 3) - width true 3) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1205 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [3]) ++ [6]) 7 6 ((((((33 - width true 1) - width true 1) - width true 3) - width true 3) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1206 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [3]) ++ [7]) 7 7 ((((((33 - width true 1) - width true 1) - width true 3) - width true 3) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1207 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [3]) ++ [9]) 7 9 ((((((33 - width true 1) - width true 1) - width true 3) - width true 3) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1208 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [3]) ++ [12]) 7 12 ((((((33 - width true 1) - width true 1) - width true 3) - width true 3) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1209 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [3]) ++ [13]) 7 13 ((((((33 - width true 1) - width true 1) - width true 3) - width true 3) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1210 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [3]) ++ [14]) 7 14 ((((((33 - width true 1) - width true 1) - width true 3) - width true 3) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1211 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [3]) ++ [15]) 7 15 ((((((33 - width true 1) - width true 1) - width true 3) - width true 3) - width true 3) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1212 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [3]) ++ [16]) 7 16 ((((((33 - width true 1) - width true 1) - width true 3) - width true 3) - width true 3) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1203 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [3]) 8 3 (((((33 - width true 1) - width true 1) - width true 3) - width true 3) - width true 3) = true :=
  checkFrom_split true ((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [3]) 7 3 (((((33 - width true 1) - width true 1) - width true 3) - width true 3) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1204
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact chk1205
      · exact chk1206
      · exact absurd h3 (by decide)
      · exact chk1207
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · exact chk1208
      · exact chk1209
      · exact chk1210
      · exact chk1211
      · exact chk1212
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1213 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [4]) 8 4 (((((33 - width true 1) - width true 1) - width true 3) - width true 3) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1214 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [5]) 8 5 (((((33 - width true 1) - width true 1) - width true 3) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1215 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [6]) 8 6 (((((33 - width true 1) - width true 1) - width true 3) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1216 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [7]) 8 7 (((((33 - width true 1) - width true 1) - width true 3) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1217 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [8]) 8 8 (((((33 - width true 1) - width true 1) - width true 3) - width true 3) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1218 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [9]) 8 9 (((((33 - width true 1) - width true 1) - width true 3) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1219 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [10]) 8 10 (((((33 - width true 1) - width true 1) - width true 3) - width true 3) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1220 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [11]) 8 11 (((((33 - width true 1) - width true 1) - width true 3) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1221 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [12]) 8 12 (((((33 - width true 1) - width true 1) - width true 3) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1222 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [13]) 8 13 (((((33 - width true 1) - width true 1) - width true 3) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1223 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [14]) 8 14 (((((33 - width true 1) - width true 1) - width true 3) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1224 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [15]) 8 15 (((((33 - width true 1) - width true 1) - width true 3) - width true 3) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1225 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) ++ [16]) 8 16 (((((33 - width true 1) - width true 1) - width true 3) - width true 3) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1202 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) 9 3 ((((33 - width true 1) - width true 1) - width true 3) - width true 3) = true :=
  checkFrom_split true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) 8 3 ((((33 - width true 1) - width true 1) - width true 3) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1203
      · exact chk1213
      · exact chk1214
      · exact chk1215
      · exact chk1216
      · exact chk1217
      · exact chk1218
      · exact chk1219
      · exact chk1220
      · exact chk1221
      · exact chk1222
      · exact chk1223
      · exact chk1224
      · exact chk1225
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1226 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [4]) 9 4 ((((33 - width true 1) - width true 1) - width true 3) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1227 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [5]) 9 5 ((((33 - width true 1) - width true 1) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1228 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [6]) 9 6 ((((33 - width true 1) - width true 1) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1229 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [7]) 9 7 ((((33 - width true 1) - width true 1) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1230 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [8]) 9 8 ((((33 - width true 1) - width true 1) - width true 3) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1231 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [9]) 9 9 ((((33 - width true 1) - width true 1) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1232 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [10]) 9 10 ((((33 - width true 1) - width true 1) - width true 3) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1233 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [11]) 9 11 ((((33 - width true 1) - width true 1) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1234 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [12]) 9 12 ((((33 - width true 1) - width true 1) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1235 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [13]) 9 13 ((((33 - width true 1) - width true 1) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1236 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [14]) 9 14 ((((33 - width true 1) - width true 1) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1237 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [15]) 9 15 ((((33 - width true 1) - width true 1) - width true 3) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1238 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [16]) 9 16 ((((33 - width true 1) - width true 1) - width true 3) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1201 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [3]) 10 3 (((33 - width true 1) - width true 1) - width true 3) = true :=
  checkFrom_split true ((([] ++ [1]) ++ [1]) ++ [3]) 9 3 (((33 - width true 1) - width true 1) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1202
      · exact chk1226
      · exact chk1227
      · exact chk1228
      · exact chk1229
      · exact chk1230
      · exact chk1231
      · exact chk1232
      · exact chk1233
      · exact chk1234
      · exact chk1235
      · exact chk1236
      · exact chk1237
      · exact chk1238
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1239 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [4]) 10 4 (((33 - width true 1) - width true 1) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1240 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [5]) 10 5 (((33 - width true 1) - width true 1) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1241 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [6]) 10 6 (((33 - width true 1) - width true 1) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1242 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [7]) 10 7 (((33 - width true 1) - width true 1) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1243 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [8]) 10 8 (((33 - width true 1) - width true 1) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1244 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [9]) 10 9 (((33 - width true 1) - width true 1) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1245 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [10]) 10 10 (((33 - width true 1) - width true 1) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1246 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [11]) 10 11 (((33 - width true 1) - width true 1) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1247 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [12]) 10 12 (((33 - width true 1) - width true 1) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1248 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [13]) 10 13 (((33 - width true 1) - width true 1) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1249 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [14]) 10 14 (((33 - width true 1) - width true 1) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1250 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [15]) 10 15 (((33 - width true 1) - width true 1) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1251 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [16]) 10 16 (((33 - width true 1) - width true 1) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk954 : checkFrom true (([] ++ [1]) ++ [1]) 11 1 ((33 - width true 1) - width true 1) = true :=
  checkFrom_split true (([] ++ [1]) ++ [1]) 10 1 ((33 - width true 1) - width true 1) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk955
      · exact chk1159
      · exact chk1201
      · exact chk1239
      · exact chk1240
      · exact chk1241
      · exact chk1242
      · exact chk1243
      · exact chk1244
      · exact chk1245
      · exact chk1246
      · exact chk1247
      · exact chk1248
      · exact chk1249
      · exact chk1250
      · exact chk1251
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1254 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) 9 2 ((((33 - width true 1) - width true 2) - width true 2) - width true 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1256 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [3]) ++ [3]) 8 3 (((((33 - width true 1) - width true 2) - width true 2) - width true 3) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1257 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [3]) ++ [5]) 8 5 (((((33 - width true 1) - width true 2) - width true 2) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1258 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [3]) ++ [6]) 8 6 (((((33 - width true 1) - width true 2) - width true 2) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1259 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [3]) ++ [7]) 8 7 (((((33 - width true 1) - width true 2) - width true 2) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1260 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [3]) ++ [9]) 8 9 (((((33 - width true 1) - width true 2) - width true 2) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1261 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [3]) ++ [11]) 8 11 (((((33 - width true 1) - width true 2) - width true 2) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1262 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [3]) ++ [12]) 8 12 (((((33 - width true 1) - width true 2) - width true 2) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1263 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [3]) ++ [13]) 8 13 (((((33 - width true 1) - width true 2) - width true 2) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1264 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [3]) ++ [14]) 8 14 (((((33 - width true 1) - width true 2) - width true 2) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1265 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [3]) ++ [15]) 8 15 (((((33 - width true 1) - width true 2) - width true 2) - width true 3) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1266 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [3]) ++ [16]) 8 16 (((((33 - width true 1) - width true 2) - width true 2) - width true 3) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1255 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [3]) 9 3 ((((33 - width true 1) - width true 2) - width true 2) - width true 3) = true :=
  checkFrom_split true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [3]) 8 3 ((((33 - width true 1) - width true 2) - width true 2) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1256
      · exact absurd h3 (by decide)
      · exact chk1257
      · exact chk1258
      · exact chk1259
      · exact absurd h3 (by decide)
      · exact chk1260
      · exact absurd h3 (by decide)
      · exact chk1261
      · exact chk1262
      · exact chk1263
      · exact chk1264
      · exact chk1265
      · exact chk1266
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1267 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [4]) 9 4 ((((33 - width true 1) - width true 2) - width true 2) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1268 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [5]) 9 5 ((((33 - width true 1) - width true 2) - width true 2) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1269 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [6]) 9 6 ((((33 - width true 1) - width true 2) - width true 2) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1270 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [7]) 9 7 ((((33 - width true 1) - width true 2) - width true 2) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1271 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [8]) 9 8 ((((33 - width true 1) - width true 2) - width true 2) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1272 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [9]) 9 9 ((((33 - width true 1) - width true 2) - width true 2) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1273 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [10]) 9 10 ((((33 - width true 1) - width true 2) - width true 2) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1274 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [11]) 9 11 ((((33 - width true 1) - width true 2) - width true 2) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1275 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [12]) 9 12 ((((33 - width true 1) - width true 2) - width true 2) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1276 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [13]) 9 13 ((((33 - width true 1) - width true 2) - width true 2) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1277 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [14]) 9 14 ((((33 - width true 1) - width true 2) - width true 2) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1278 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [15]) 9 15 ((((33 - width true 1) - width true 2) - width true 2) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1279 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [16]) 9 16 ((((33 - width true 1) - width true 2) - width true 2) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1253 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [2]) 10 2 (((33 - width true 1) - width true 2) - width true 2) = true :=
  checkFrom_split true ((([] ++ [1]) ++ [2]) ++ [2]) 9 2 (((33 - width true 1) - width true 2) - width true 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1254
      · exact chk1255
      · exact chk1267
      · exact chk1268
      · exact chk1269
      · exact chk1270
      · exact chk1271
      · exact chk1272
      · exact chk1273
      · exact chk1274
      · exact chk1275
      · exact chk1276
      · exact chk1277
      · exact chk1278
      · exact chk1279
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1282 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [3]) 8 3 (((((33 - width true 1) - width true 2) - width true 3) - width true 3) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1283 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [4]) 8 4 (((((33 - width true 1) - width true 2) - width true 3) - width true 3) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1284 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [5]) 8 5 (((((33 - width true 1) - width true 2) - width true 3) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1285 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [6]) 8 6 (((((33 - width true 1) - width true 2) - width true 3) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1286 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [7]) 8 7 (((((33 - width true 1) - width true 2) - width true 3) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1287 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [9]) 8 9 (((((33 - width true 1) - width true 2) - width true 3) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1288 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [11]) 8 11 (((((33 - width true 1) - width true 2) - width true 3) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1289 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [12]) 8 12 (((((33 - width true 1) - width true 2) - width true 3) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1290 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [13]) 8 13 (((((33 - width true 1) - width true 2) - width true 3) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1291 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [14]) 8 14 (((((33 - width true 1) - width true 2) - width true 3) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1292 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [15]) 8 15 (((((33 - width true 1) - width true 2) - width true 3) - width true 3) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1293 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [16]) 8 16 (((((33 - width true 1) - width true 2) - width true 3) - width true 3) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1281 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) 9 3 ((((33 - width true 1) - width true 2) - width true 3) - width true 3) = true :=
  checkFrom_split true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) 8 3 ((((33 - width true 1) - width true 2) - width true 3) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1282
      · exact chk1283
      · exact chk1284
      · exact chk1285
      · exact chk1286
      · exact absurd h3 (by decide)
      · exact chk1287
      · exact absurd h3 (by decide)
      · exact chk1288
      · exact chk1289
      · exact chk1290
      · exact chk1291
      · exact chk1292
      · exact chk1293
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1294 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [4]) 9 4 ((((33 - width true 1) - width true 2) - width true 3) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1295 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [5]) 9 5 ((((33 - width true 1) - width true 2) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1296 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [6]) 9 6 ((((33 - width true 1) - width true 2) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1297 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [7]) 9 7 ((((33 - width true 1) - width true 2) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1298 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [8]) 9 8 ((((33 - width true 1) - width true 2) - width true 3) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1299 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [9]) 9 9 ((((33 - width true 1) - width true 2) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1300 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [10]) 9 10 ((((33 - width true 1) - width true 2) - width true 3) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1301 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [11]) 9 11 ((((33 - width true 1) - width true 2) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1302 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [12]) 9 12 ((((33 - width true 1) - width true 2) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1303 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [13]) 9 13 ((((33 - width true 1) - width true 2) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1304 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [14]) 9 14 ((((33 - width true 1) - width true 2) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1305 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [15]) 9 15 ((((33 - width true 1) - width true 2) - width true 3) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1306 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [16]) 9 16 ((((33 - width true 1) - width true 2) - width true 3) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1280 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [3]) 10 3 (((33 - width true 1) - width true 2) - width true 3) = true :=
  checkFrom_split true ((([] ++ [1]) ++ [2]) ++ [3]) 9 3 (((33 - width true 1) - width true 2) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1281
      · exact chk1294
      · exact chk1295
      · exact chk1296
      · exact chk1297
      · exact chk1298
      · exact chk1299
      · exact chk1300
      · exact chk1301
      · exact chk1302
      · exact chk1303
      · exact chk1304
      · exact chk1305
      · exact chk1306
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1307 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [4]) 10 4 (((33 - width true 1) - width true 2) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1308 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [5]) 10 5 (((33 - width true 1) - width true 2) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1309 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [6]) 10 6 (((33 - width true 1) - width true 2) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1310 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [7]) 10 7 (((33 - width true 1) - width true 2) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1311 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [8]) 10 8 (((33 - width true 1) - width true 2) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1312 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [9]) 10 9 (((33 - width true 1) - width true 2) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1313 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [10]) 10 10 (((33 - width true 1) - width true 2) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1314 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [11]) 10 11 (((33 - width true 1) - width true 2) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1315 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [12]) 10 12 (((33 - width true 1) - width true 2) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1316 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [13]) 10 13 (((33 - width true 1) - width true 2) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1317 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [14]) 10 14 (((33 - width true 1) - width true 2) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1318 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [15]) 10 15 (((33 - width true 1) - width true 2) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1319 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [16]) 10 16 (((33 - width true 1) - width true 2) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1252 : checkFrom true (([] ++ [1]) ++ [2]) 11 2 ((33 - width true 1) - width true 2) = true :=
  checkFrom_split true (([] ++ [1]) ++ [2]) 10 2 ((33 - width true 1) - width true 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1253
      · exact chk1280
      · exact chk1307
      · exact chk1308
      · exact chk1309
      · exact chk1310
      · exact chk1311
      · exact chk1312
      · exact chk1313
      · exact chk1314
      · exact chk1315
      · exact chk1316
      · exact chk1317
      · exact chk1318
      · exact chk1319
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1323 : checkFrom true ((((([] ++ [1]) ++ [3]) ++ [3]) ++ [3]) ++ [3]) 8 3 (((((33 - width true 1) - width true 3) - width true 3) - width true 3) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1324 : checkFrom true ((((([] ++ [1]) ++ [3]) ++ [3]) ++ [3]) ++ [4]) 8 4 (((((33 - width true 1) - width true 3) - width true 3) - width true 3) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1325 : checkFrom true ((((([] ++ [1]) ++ [3]) ++ [3]) ++ [3]) ++ [5]) 8 5 (((((33 - width true 1) - width true 3) - width true 3) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1326 : checkFrom true ((((([] ++ [1]) ++ [3]) ++ [3]) ++ [3]) ++ [6]) 8 6 (((((33 - width true 1) - width true 3) - width true 3) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1327 : checkFrom true ((((([] ++ [1]) ++ [3]) ++ [3]) ++ [3]) ++ [7]) 8 7 (((((33 - width true 1) - width true 3) - width true 3) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1328 : checkFrom true ((((([] ++ [1]) ++ [3]) ++ [3]) ++ [3]) ++ [9]) 8 9 (((((33 - width true 1) - width true 3) - width true 3) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1329 : checkFrom true ((((([] ++ [1]) ++ [3]) ++ [3]) ++ [3]) ++ [11]) 8 11 (((((33 - width true 1) - width true 3) - width true 3) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1330 : checkFrom true ((((([] ++ [1]) ++ [3]) ++ [3]) ++ [3]) ++ [12]) 8 12 (((((33 - width true 1) - width true 3) - width true 3) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1331 : checkFrom true ((((([] ++ [1]) ++ [3]) ++ [3]) ++ [3]) ++ [13]) 8 13 (((((33 - width true 1) - width true 3) - width true 3) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1332 : checkFrom true ((((([] ++ [1]) ++ [3]) ++ [3]) ++ [3]) ++ [14]) 8 14 (((((33 - width true 1) - width true 3) - width true 3) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1333 : checkFrom true ((((([] ++ [1]) ++ [3]) ++ [3]) ++ [3]) ++ [15]) 8 15 (((((33 - width true 1) - width true 3) - width true 3) - width true 3) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1334 : checkFrom true ((((([] ++ [1]) ++ [3]) ++ [3]) ++ [3]) ++ [16]) 8 16 (((((33 - width true 1) - width true 3) - width true 3) - width true 3) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1322 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [3]) 9 3 ((((33 - width true 1) - width true 3) - width true 3) - width true 3) = true :=
  checkFrom_split true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [3]) 8 3 ((((33 - width true 1) - width true 3) - width true 3) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1323
      · exact chk1324
      · exact chk1325
      · exact chk1326
      · exact chk1327
      · exact absurd h3 (by decide)
      · exact chk1328
      · exact absurd h3 (by decide)
      · exact chk1329
      · exact chk1330
      · exact chk1331
      · exact chk1332
      · exact chk1333
      · exact chk1334
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1335 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [4]) 9 4 ((((33 - width true 1) - width true 3) - width true 3) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1336 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [5]) 9 5 ((((33 - width true 1) - width true 3) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1337 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [6]) 9 6 ((((33 - width true 1) - width true 3) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1338 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [7]) 9 7 ((((33 - width true 1) - width true 3) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1339 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [8]) 9 8 ((((33 - width true 1) - width true 3) - width true 3) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1340 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [9]) 9 9 ((((33 - width true 1) - width true 3) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1341 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [10]) 9 10 ((((33 - width true 1) - width true 3) - width true 3) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1342 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [11]) 9 11 ((((33 - width true 1) - width true 3) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1343 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [12]) 9 12 ((((33 - width true 1) - width true 3) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1344 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [13]) 9 13 ((((33 - width true 1) - width true 3) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1345 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [14]) 9 14 ((((33 - width true 1) - width true 3) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1346 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [15]) 9 15 ((((33 - width true 1) - width true 3) - width true 3) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1347 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [16]) 9 16 ((((33 - width true 1) - width true 3) - width true 3) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1321 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [3]) 10 3 (((33 - width true 1) - width true 3) - width true 3) = true :=
  checkFrom_split true ((([] ++ [1]) ++ [3]) ++ [3]) 9 3 (((33 - width true 1) - width true 3) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1322
      · exact chk1335
      · exact chk1336
      · exact chk1337
      · exact chk1338
      · exact chk1339
      · exact chk1340
      · exact chk1341
      · exact chk1342
      · exact chk1343
      · exact chk1344
      · exact chk1345
      · exact chk1346
      · exact chk1347
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1348 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [4]) 10 4 (((33 - width true 1) - width true 3) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1349 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [5]) 10 5 (((33 - width true 1) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1350 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [6]) 10 6 (((33 - width true 1) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1351 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [7]) 10 7 (((33 - width true 1) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1352 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [8]) 10 8 (((33 - width true 1) - width true 3) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1353 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [9]) 10 9 (((33 - width true 1) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1354 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [10]) 10 10 (((33 - width true 1) - width true 3) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1355 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [11]) 10 11 (((33 - width true 1) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1356 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [12]) 10 12 (((33 - width true 1) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1357 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [13]) 10 13 (((33 - width true 1) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1358 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [14]) 10 14 (((33 - width true 1) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1359 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [15]) 10 15 (((33 - width true 1) - width true 3) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1360 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [16]) 10 16 (((33 - width true 1) - width true 3) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1320 : checkFrom true (([] ++ [1]) ++ [3]) 11 3 ((33 - width true 1) - width true 3) = true :=
  checkFrom_split true (([] ++ [1]) ++ [3]) 10 3 ((33 - width true 1) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1321
      · exact chk1348
      · exact chk1349
      · exact chk1350
      · exact chk1351
      · exact chk1352
      · exact chk1353
      · exact chk1354
      · exact chk1355
      · exact chk1356
      · exact chk1357
      · exact chk1358
      · exact chk1359
      · exact chk1360
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1361 : checkFrom true (([] ++ [1]) ++ [4]) 11 4 ((33 - width true 1) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1362 : checkFrom true (([] ++ [1]) ++ [5]) 11 5 ((33 - width true 1) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1363 : checkFrom true (([] ++ [1]) ++ [6]) 11 6 ((33 - width true 1) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1364 : checkFrom true (([] ++ [1]) ++ [7]) 11 7 ((33 - width true 1) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1365 : checkFrom true (([] ++ [1]) ++ [8]) 11 8 ((33 - width true 1) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1366 : checkFrom true (([] ++ [1]) ++ [9]) 11 9 ((33 - width true 1) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1367 : checkFrom true (([] ++ [1]) ++ [10]) 11 10 ((33 - width true 1) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1368 : checkFrom true (([] ++ [1]) ++ [11]) 11 11 ((33 - width true 1) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1369 : checkFrom true (([] ++ [1]) ++ [12]) 11 12 ((33 - width true 1) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1370 : checkFrom true (([] ++ [1]) ++ [13]) 11 13 ((33 - width true 1) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1371 : checkFrom true (([] ++ [1]) ++ [14]) 11 14 ((33 - width true 1) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1372 : checkFrom true (([] ++ [1]) ++ [15]) 11 15 ((33 - width true 1) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1373 : checkFrom true (([] ++ [1]) ++ [16]) 11 16 ((33 - width true 1) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk953 : checkFrom true ([] ++ [1]) 12 1 (33 - width true 1) = true :=
  checkFrom_split true ([] ++ [1]) 11 1 (33 - width true 1) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk954
      · exact chk1252
      · exact chk1320
      · exact chk1361
      · exact chk1362
      · exact chk1363
      · exact chk1364
      · exact chk1365
      · exact chk1366
      · exact chk1367
      · exact chk1368
      · exact chk1369
      · exact chk1370
      · exact chk1371
      · exact chk1372
      · exact chk1373
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1377 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [2]) 9 2 ((((33 - width true 2) - width true 2) - width true 2) - width true 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1378 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [3]) 9 3 ((((33 - width true 2) - width true 2) - width true 2) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1379 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [4]) 9 4 ((((33 - width true 2) - width true 2) - width true 2) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1380 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [5]) 9 5 ((((33 - width true 2) - width true 2) - width true 2) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1381 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [6]) 9 6 ((((33 - width true 2) - width true 2) - width true 2) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1382 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [7]) 9 7 ((((33 - width true 2) - width true 2) - width true 2) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1383 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [9]) 9 9 ((((33 - width true 2) - width true 2) - width true 2) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1384 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [10]) 9 10 ((((33 - width true 2) - width true 2) - width true 2) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1385 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [11]) 9 11 ((((33 - width true 2) - width true 2) - width true 2) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1386 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [12]) 9 12 ((((33 - width true 2) - width true 2) - width true 2) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1387 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [13]) 9 13 ((((33 - width true 2) - width true 2) - width true 2) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1388 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [14]) 9 14 ((((33 - width true 2) - width true 2) - width true 2) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1389 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [15]) 9 15 ((((33 - width true 2) - width true 2) - width true 2) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1390 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [16]) 9 16 ((((33 - width true 2) - width true 2) - width true 2) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1376 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [2]) 10 2 (((33 - width true 2) - width true 2) - width true 2) = true :=
  checkFrom_split true ((([] ++ [2]) ++ [2]) ++ [2]) 9 2 (((33 - width true 2) - width true 2) - width true 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1377
      · exact chk1378
      · exact chk1379
      · exact chk1380
      · exact chk1381
      · exact chk1382
      · exact absurd h3 (by decide)
      · exact chk1383
      · exact chk1384
      · exact chk1385
      · exact chk1386
      · exact chk1387
      · exact chk1388
      · exact chk1389
      · exact chk1390
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1392 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [3]) 9 3 ((((33 - width true 2) - width true 2) - width true 3) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1393 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [4]) 9 4 ((((33 - width true 2) - width true 2) - width true 3) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1394 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [5]) 9 5 ((((33 - width true 2) - width true 2) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1395 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [6]) 9 6 ((((33 - width true 2) - width true 2) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1396 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [7]) 9 7 ((((33 - width true 2) - width true 2) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1397 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [8]) 9 8 ((((33 - width true 2) - width true 2) - width true 3) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1398 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [9]) 9 9 ((((33 - width true 2) - width true 2) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1399 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [10]) 9 10 ((((33 - width true 2) - width true 2) - width true 3) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1400 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [11]) 9 11 ((((33 - width true 2) - width true 2) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1401 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [12]) 9 12 ((((33 - width true 2) - width true 2) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1402 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [13]) 9 13 ((((33 - width true 2) - width true 2) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1403 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [14]) 9 14 ((((33 - width true 2) - width true 2) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1404 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [15]) 9 15 ((((33 - width true 2) - width true 2) - width true 3) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1405 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [16]) 9 16 ((((33 - width true 2) - width true 2) - width true 3) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1391 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [3]) 10 3 (((33 - width true 2) - width true 2) - width true 3) = true :=
  checkFrom_split true ((([] ++ [2]) ++ [2]) ++ [3]) 9 3 (((33 - width true 2) - width true 2) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1392
      · exact chk1393
      · exact chk1394
      · exact chk1395
      · exact chk1396
      · exact chk1397
      · exact chk1398
      · exact chk1399
      · exact chk1400
      · exact chk1401
      · exact chk1402
      · exact chk1403
      · exact chk1404
      · exact chk1405
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1406 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [4]) 10 4 (((33 - width true 2) - width true 2) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1407 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [5]) 10 5 (((33 - width true 2) - width true 2) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1408 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [6]) 10 6 (((33 - width true 2) - width true 2) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1409 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [7]) 10 7 (((33 - width true 2) - width true 2) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1410 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [8]) 10 8 (((33 - width true 2) - width true 2) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1411 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [9]) 10 9 (((33 - width true 2) - width true 2) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1412 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [10]) 10 10 (((33 - width true 2) - width true 2) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1413 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [11]) 10 11 (((33 - width true 2) - width true 2) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1414 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [12]) 10 12 (((33 - width true 2) - width true 2) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1415 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [13]) 10 13 (((33 - width true 2) - width true 2) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1416 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [14]) 10 14 (((33 - width true 2) - width true 2) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1417 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [15]) 10 15 (((33 - width true 2) - width true 2) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1418 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [16]) 10 16 (((33 - width true 2) - width true 2) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1375 : checkFrom true (([] ++ [2]) ++ [2]) 11 2 ((33 - width true 2) - width true 2) = true :=
  checkFrom_split true (([] ++ [2]) ++ [2]) 10 2 ((33 - width true 2) - width true 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1376
      · exact chk1391
      · exact chk1406
      · exact chk1407
      · exact chk1408
      · exact chk1409
      · exact chk1410
      · exact chk1411
      · exact chk1412
      · exact chk1413
      · exact chk1414
      · exact chk1415
      · exact chk1416
      · exact chk1417
      · exact chk1418
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1421 : checkFrom true (((([] ++ [2]) ++ [3]) ++ [3]) ++ [3]) 9 3 ((((33 - width true 2) - width true 3) - width true 3) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1422 : checkFrom true (((([] ++ [2]) ++ [3]) ++ [3]) ++ [4]) 9 4 ((((33 - width true 2) - width true 3) - width true 3) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1423 : checkFrom true (((([] ++ [2]) ++ [3]) ++ [3]) ++ [5]) 9 5 ((((33 - width true 2) - width true 3) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1424 : checkFrom true (((([] ++ [2]) ++ [3]) ++ [3]) ++ [6]) 9 6 ((((33 - width true 2) - width true 3) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1425 : checkFrom true (((([] ++ [2]) ++ [3]) ++ [3]) ++ [7]) 9 7 ((((33 - width true 2) - width true 3) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1426 : checkFrom true (((([] ++ [2]) ++ [3]) ++ [3]) ++ [8]) 9 8 ((((33 - width true 2) - width true 3) - width true 3) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1427 : checkFrom true (((([] ++ [2]) ++ [3]) ++ [3]) ++ [9]) 9 9 ((((33 - width true 2) - width true 3) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1428 : checkFrom true (((([] ++ [2]) ++ [3]) ++ [3]) ++ [10]) 9 10 ((((33 - width true 2) - width true 3) - width true 3) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1429 : checkFrom true (((([] ++ [2]) ++ [3]) ++ [3]) ++ [11]) 9 11 ((((33 - width true 2) - width true 3) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1430 : checkFrom true (((([] ++ [2]) ++ [3]) ++ [3]) ++ [12]) 9 12 ((((33 - width true 2) - width true 3) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1431 : checkFrom true (((([] ++ [2]) ++ [3]) ++ [3]) ++ [13]) 9 13 ((((33 - width true 2) - width true 3) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1432 : checkFrom true (((([] ++ [2]) ++ [3]) ++ [3]) ++ [14]) 9 14 ((((33 - width true 2) - width true 3) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1433 : checkFrom true (((([] ++ [2]) ++ [3]) ++ [3]) ++ [15]) 9 15 ((((33 - width true 2) - width true 3) - width true 3) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1434 : checkFrom true (((([] ++ [2]) ++ [3]) ++ [3]) ++ [16]) 9 16 ((((33 - width true 2) - width true 3) - width true 3) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1420 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [3]) 10 3 (((33 - width true 2) - width true 3) - width true 3) = true :=
  checkFrom_split true ((([] ++ [2]) ++ [3]) ++ [3]) 9 3 (((33 - width true 2) - width true 3) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1421
      · exact chk1422
      · exact chk1423
      · exact chk1424
      · exact chk1425
      · exact chk1426
      · exact chk1427
      · exact chk1428
      · exact chk1429
      · exact chk1430
      · exact chk1431
      · exact chk1432
      · exact chk1433
      · exact chk1434
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1435 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [4]) 10 4 (((33 - width true 2) - width true 3) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1436 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [5]) 10 5 (((33 - width true 2) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1437 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [6]) 10 6 (((33 - width true 2) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1438 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [7]) 10 7 (((33 - width true 2) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1439 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [8]) 10 8 (((33 - width true 2) - width true 3) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1440 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [9]) 10 9 (((33 - width true 2) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1441 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [10]) 10 10 (((33 - width true 2) - width true 3) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1442 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [11]) 10 11 (((33 - width true 2) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1443 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [12]) 10 12 (((33 - width true 2) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1444 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [13]) 10 13 (((33 - width true 2) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1445 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [14]) 10 14 (((33 - width true 2) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1446 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [15]) 10 15 (((33 - width true 2) - width true 3) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1447 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [16]) 10 16 (((33 - width true 2) - width true 3) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1419 : checkFrom true (([] ++ [2]) ++ [3]) 11 3 ((33 - width true 2) - width true 3) = true :=
  checkFrom_split true (([] ++ [2]) ++ [3]) 10 3 ((33 - width true 2) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1420
      · exact chk1435
      · exact chk1436
      · exact chk1437
      · exact chk1438
      · exact chk1439
      · exact chk1440
      · exact chk1441
      · exact chk1442
      · exact chk1443
      · exact chk1444
      · exact chk1445
      · exact chk1446
      · exact chk1447
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1448 : checkFrom true (([] ++ [2]) ++ [4]) 11 4 ((33 - width true 2) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1449 : checkFrom true (([] ++ [2]) ++ [5]) 11 5 ((33 - width true 2) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1450 : checkFrom true (([] ++ [2]) ++ [6]) 11 6 ((33 - width true 2) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1451 : checkFrom true (([] ++ [2]) ++ [7]) 11 7 ((33 - width true 2) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1452 : checkFrom true (([] ++ [2]) ++ [8]) 11 8 ((33 - width true 2) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1453 : checkFrom true (([] ++ [2]) ++ [9]) 11 9 ((33 - width true 2) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1454 : checkFrom true (([] ++ [2]) ++ [10]) 11 10 ((33 - width true 2) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1455 : checkFrom true (([] ++ [2]) ++ [11]) 11 11 ((33 - width true 2) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1456 : checkFrom true (([] ++ [2]) ++ [12]) 11 12 ((33 - width true 2) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1457 : checkFrom true (([] ++ [2]) ++ [13]) 11 13 ((33 - width true 2) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1458 : checkFrom true (([] ++ [2]) ++ [14]) 11 14 ((33 - width true 2) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1459 : checkFrom true (([] ++ [2]) ++ [15]) 11 15 ((33 - width true 2) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1460 : checkFrom true (([] ++ [2]) ++ [16]) 11 16 ((33 - width true 2) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1374 : checkFrom true ([] ++ [2]) 12 2 (33 - width true 2) = true :=
  checkFrom_split true ([] ++ [2]) 11 2 (33 - width true 2) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1375
      · exact chk1419
      · exact chk1448
      · exact chk1449
      · exact chk1450
      · exact chk1451
      · exact chk1452
      · exact chk1453
      · exact chk1454
      · exact chk1455
      · exact chk1456
      · exact chk1457
      · exact chk1458
      · exact chk1459
      · exact chk1460
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1465 : checkFrom true ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [3]) ++ [3]) 8 3 (((((33 - width true 3) - width true 3) - width true 3) - width true 3) - width true 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1466 : checkFrom true ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [3]) ++ [5]) 8 5 (((((33 - width true 3) - width true 3) - width true 3) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1467 : checkFrom true ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [3]) ++ [6]) 8 6 (((((33 - width true 3) - width true 3) - width true 3) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1468 : checkFrom true ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [3]) ++ [7]) 8 7 (((((33 - width true 3) - width true 3) - width true 3) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1469 : checkFrom true ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [3]) ++ [9]) 8 9 (((((33 - width true 3) - width true 3) - width true 3) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1470 : checkFrom true ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [3]) ++ [11]) 8 11 (((((33 - width true 3) - width true 3) - width true 3) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1471 : checkFrom true ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [3]) ++ [12]) 8 12 (((((33 - width true 3) - width true 3) - width true 3) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1472 : checkFrom true ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [3]) ++ [13]) 8 13 (((((33 - width true 3) - width true 3) - width true 3) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1473 : checkFrom true ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [3]) ++ [14]) 8 14 (((((33 - width true 3) - width true 3) - width true 3) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1474 : checkFrom true ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [3]) ++ [15]) 8 15 (((((33 - width true 3) - width true 3) - width true 3) - width true 3) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1475 : checkFrom true ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [3]) ++ [16]) 8 16 (((((33 - width true 3) - width true 3) - width true 3) - width true 3) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1464 : checkFrom true (((([] ++ [3]) ++ [3]) ++ [3]) ++ [3]) 9 3 ((((33 - width true 3) - width true 3) - width true 3) - width true 3) = true :=
  checkFrom_split true (((([] ++ [3]) ++ [3]) ++ [3]) ++ [3]) 8 3 ((((33 - width true 3) - width true 3) - width true 3) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1465
      · exact absurd h3 (by decide)
      · exact chk1466
      · exact chk1467
      · exact chk1468
      · exact absurd h3 (by decide)
      · exact chk1469
      · exact absurd h3 (by decide)
      · exact chk1470
      · exact chk1471
      · exact chk1472
      · exact chk1473
      · exact chk1474
      · exact chk1475
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1476 : checkFrom true (((([] ++ [3]) ++ [3]) ++ [3]) ++ [4]) 9 4 ((((33 - width true 3) - width true 3) - width true 3) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1477 : checkFrom true (((([] ++ [3]) ++ [3]) ++ [3]) ++ [5]) 9 5 ((((33 - width true 3) - width true 3) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1478 : checkFrom true (((([] ++ [3]) ++ [3]) ++ [3]) ++ [6]) 9 6 ((((33 - width true 3) - width true 3) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1479 : checkFrom true (((([] ++ [3]) ++ [3]) ++ [3]) ++ [7]) 9 7 ((((33 - width true 3) - width true 3) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1480 : checkFrom true (((([] ++ [3]) ++ [3]) ++ [3]) ++ [8]) 9 8 ((((33 - width true 3) - width true 3) - width true 3) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1481 : checkFrom true (((([] ++ [3]) ++ [3]) ++ [3]) ++ [9]) 9 9 ((((33 - width true 3) - width true 3) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1482 : checkFrom true (((([] ++ [3]) ++ [3]) ++ [3]) ++ [10]) 9 10 ((((33 - width true 3) - width true 3) - width true 3) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1483 : checkFrom true (((([] ++ [3]) ++ [3]) ++ [3]) ++ [11]) 9 11 ((((33 - width true 3) - width true 3) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1484 : checkFrom true (((([] ++ [3]) ++ [3]) ++ [3]) ++ [12]) 9 12 ((((33 - width true 3) - width true 3) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1485 : checkFrom true (((([] ++ [3]) ++ [3]) ++ [3]) ++ [13]) 9 13 ((((33 - width true 3) - width true 3) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1486 : checkFrom true (((([] ++ [3]) ++ [3]) ++ [3]) ++ [14]) 9 14 ((((33 - width true 3) - width true 3) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1487 : checkFrom true (((([] ++ [3]) ++ [3]) ++ [3]) ++ [15]) 9 15 ((((33 - width true 3) - width true 3) - width true 3) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1488 : checkFrom true (((([] ++ [3]) ++ [3]) ++ [3]) ++ [16]) 9 16 ((((33 - width true 3) - width true 3) - width true 3) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1463 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [3]) 10 3 (((33 - width true 3) - width true 3) - width true 3) = true :=
  checkFrom_split true ((([] ++ [3]) ++ [3]) ++ [3]) 9 3 (((33 - width true 3) - width true 3) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1464
      · exact chk1476
      · exact chk1477
      · exact chk1478
      · exact chk1479
      · exact chk1480
      · exact chk1481
      · exact chk1482
      · exact chk1483
      · exact chk1484
      · exact chk1485
      · exact chk1486
      · exact chk1487
      · exact chk1488
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1489 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [4]) 10 4 (((33 - width true 3) - width true 3) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1490 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [5]) 10 5 (((33 - width true 3) - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1491 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [6]) 10 6 (((33 - width true 3) - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1492 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [7]) 10 7 (((33 - width true 3) - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1493 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [8]) 10 8 (((33 - width true 3) - width true 3) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1494 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [9]) 10 9 (((33 - width true 3) - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1495 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [10]) 10 10 (((33 - width true 3) - width true 3) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1496 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [11]) 10 11 (((33 - width true 3) - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1497 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [12]) 10 12 (((33 - width true 3) - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1498 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [13]) 10 13 (((33 - width true 3) - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1499 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [14]) 10 14 (((33 - width true 3) - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1500 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [15]) 10 15 (((33 - width true 3) - width true 3) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1501 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [16]) 10 16 (((33 - width true 3) - width true 3) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1462 : checkFrom true (([] ++ [3]) ++ [3]) 11 3 ((33 - width true 3) - width true 3) = true :=
  checkFrom_split true (([] ++ [3]) ++ [3]) 10 3 ((33 - width true 3) - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1463
      · exact chk1489
      · exact chk1490
      · exact chk1491
      · exact chk1492
      · exact chk1493
      · exact chk1494
      · exact chk1495
      · exact chk1496
      · exact chk1497
      · exact chk1498
      · exact chk1499
      · exact chk1500
      · exact chk1501
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1502 : checkFrom true (([] ++ [3]) ++ [4]) 11 4 ((33 - width true 3) - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1503 : checkFrom true (([] ++ [3]) ++ [5]) 11 5 ((33 - width true 3) - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1504 : checkFrom true (([] ++ [3]) ++ [6]) 11 6 ((33 - width true 3) - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1505 : checkFrom true (([] ++ [3]) ++ [7]) 11 7 ((33 - width true 3) - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1506 : checkFrom true (([] ++ [3]) ++ [8]) 11 8 ((33 - width true 3) - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1507 : checkFrom true (([] ++ [3]) ++ [9]) 11 9 ((33 - width true 3) - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1508 : checkFrom true (([] ++ [3]) ++ [10]) 11 10 ((33 - width true 3) - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1509 : checkFrom true (([] ++ [3]) ++ [11]) 11 11 ((33 - width true 3) - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1510 : checkFrom true (([] ++ [3]) ++ [12]) 11 12 ((33 - width true 3) - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1511 : checkFrom true (([] ++ [3]) ++ [13]) 11 13 ((33 - width true 3) - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1512 : checkFrom true (([] ++ [3]) ++ [14]) 11 14 ((33 - width true 3) - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1513 : checkFrom true (([] ++ [3]) ++ [15]) 11 15 ((33 - width true 3) - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1514 : checkFrom true (([] ++ [3]) ++ [16]) 11 16 ((33 - width true 3) - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1461 : checkFrom true ([] ++ [3]) 12 3 (33 - width true 3) = true :=
  checkFrom_split true ([] ++ [3]) 11 3 (33 - width true 3) (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1462
      · exact chk1502
      · exact chk1503
      · exact chk1504
      · exact chk1505
      · exact chk1506
      · exact chk1507
      · exact chk1508
      · exact chk1509
      · exact chk1510
      · exact chk1511
      · exact chk1512
      · exact chk1513
      · exact chk1514
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1515 : checkFrom true ([] ++ [4]) 12 4 (33 - width true 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1516 : checkFrom true ([] ++ [5]) 12 5 (33 - width true 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1517 : checkFrom true ([] ++ [6]) 12 6 (33 - width true 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1518 : checkFrom true ([] ++ [7]) 12 7 (33 - width true 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1519 : checkFrom true ([] ++ [8]) 12 8 (33 - width true 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1520 : checkFrom true ([] ++ [9]) 12 9 (33 - width true 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1521 : checkFrom true ([] ++ [10]) 12 10 (33 - width true 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1522 : checkFrom true ([] ++ [11]) 12 11 (33 - width true 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1523 : checkFrom true ([] ++ [12]) 12 12 (33 - width true 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1524 : checkFrom true ([] ++ [13]) 12 13 (33 - width true 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1525 : checkFrom true ([] ++ [14]) 12 14 (33 - width true 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1526 : checkFrom true ([] ++ [15]) 12 15 (33 - width true 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1527 : checkFrom true ([] ++ [16]) 12 16 (33 - width true 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk818 : checkFrom true [] 13 0 33 = true :=
  checkFrom_split true [] 12 0 33 (by decide +kernel)
    (fun k h1 h2 h3 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk819
      · exact chk953
      · exact chk1374
      · exact chk1461
      · exact chk1515
      · exact chk1516
      · exact chk1517
      · exact chk1518
      · exact chk1519
      · exact chk1520
      · exact chk1521
      · exact chk1522
      · exact chk1523
      · exact chk1524
      · exact chk1525
      · exact chk1526
      · exact chk1527
    )

theorem profilesCheck (side : Bool) :
    (enumProfile side 13 0 33).all (profileOK side) = true := by
  have h : checkFrom side [] 13 0 33 = true := by
    cases side
    · exact chk1
    · exact chk818
  simpa [checkFrom] using h

theorem paymentsCheck : ∀ k : Fin 17,
    payment false k.val * (width true k.val : ℤ) +
      payment true k.val * (width false k.val : ℤ) ≤
      slotBudget + anchorBudget * (isAnchor k.val : ℤ) + costBudget * (cost k.val : ℤ) := by decide +kernel

theorem costBudget_nonneg : 0 ≤ costBudget := by decide +kernel

theorem finalBudget : 25 * (base false + base true) + 13 * slotBudget +
    6 * anchorBudget + 8 * costBudget < (80000 : ℤ) := by decide +kernel

theorem enumProfile_complete (side : Bool) (n lo cap : ℕ) (p : List ℕ)
    (hn : p.length ≤ n) (hlo : ∀ k ∈ p, lo ≤ k ∧ k < 17)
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
    (hw : widths (!side) q ≤ 33) :
    minCharge side p r ≤ signedCharge side q := by
  rw [minCharge, ite_eq_right (by omega)]
  apply foldr_min_mem
  exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨List.mem_sublists.mpr hsub, by simp [hl, hw]⟩, rfl⟩

theorem profile_bound (side : Bool) (p rs : List ℕ)
    (hlen : p.length ≤ 13) (hb : ∀ k ∈ p, k < 17) (hs : p.Pairwise (· ≤ ·))
    (hw₁ : 20 ≤ widths side p) (hw₂ : widths side p ≤ 33)
    (ha : tally isAnchor p ≤ 6) (hc : tally cost p ≤ 8)
    (he : rs.sum = widths side p - 20) (hpos : ∀ r ∈ rs, 0 < r) :
    1000 * score rs.sum (tally (fun r => r*r) rs) ≤
      ((base side + (p.map (payment side)).sum + (rs.map (minCharge side p)).sum : ℤ) : ℝ) := by
  have hprof := enumProfile_complete side 13 0 33 p hlen (fun k hk => ⟨Nat.zero_le _, hb k hk⟩) hs hw₂
  have hp := List.all_eq_true.mp (profilesCheck side) p hprof
  have hh : 20 ≤ widths side p ∧ tally isAnchor p ≤ 6 ∧ tally cost p ≤ 8 := ⟨hw₁, ha, hc⟩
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
      (34 ≤ r.val*c.val → ∃ s : Fin 17, width false s.val = r.val ∧ width true s.val = c.val) := by
  decide +kernel

theorem classify (B : Ix → Ix → Bool) (R C : Rects)
    (hB : WellSpaced B) (hD : WellSpaced (dual B)) (hc : GoodCover B R C)
    (k : Fin 13) (ha : area R C k ≤ 44) :
    (area R C k = 44 ∨ area R C k ≤ 42) ∧
      (34 ≤ area R C k → ∃ s : Fin 17,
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

theorem anchor_cost_check : ∀ k : Fin 17,
    isAnchor k.val = (if width false k.val * width true k.val = 44 then 1 else 0) ∧
    cost k.val = ((if width false k.val * width true k.val = 44 then 44 else 42) -
      width false k.val * width true k.val) := by decide +kernel

abbrev K := Fin 13
abbrev Sh := K → Fin 17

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
    (sig sh p).length ≤ 13 ∧ (∀ n ∈ sig sh p, n < 17) ∧ (sig sh p).Pairwise (· ≤ ·) := by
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
    (he : ∀ i, exSum B P Q i ≤ 13) (he' : ∀ i, exSum (dual B) Q P i ≤ 13)
    (ha : (∑ k, isAnchor (sh k).val) = 6) (hb : (∑ k, cost (sh k).val) ≤ 8)
    (i : Ix) :
    1000 * score (exSum B P Q i) (exQuad B P Q i) ≤ (vertexCredit side sh B P Q i : ℝ) := by
  let p := localSig sh P i
  let z := excess B P Q i
  let ls := positiveCells z
  let rs := ls.map z
  have hp : p.length ≤ 13 ∧ (∀ k ∈ p, k < 17) ∧ p.Pairwise (· ≤ ·) :=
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
        have hwc : widths (!side) (cellSig sh P Q i j) ≤ 33 := by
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
    (h4 : (Finset.univ.filter (fun k => area R C k = 44)).card = 6) : False := by
  let cap : K → ℕ := fun k => if area R C k = 44 then 44 else 42
  have hcap (k : K) : area R C k ≤ cap k := by
    rcases (classify B R C hB hD hc k (ha k)).1 with h | h
    · simp [cap, h]
    · have hn : area R C k ≠ 44 := by omega
      simpa [cap, hn] using h
  have hbase : (∑ k, cap k) = 558 := by
    have h (k : K) : cap k = 42 + 2 * (if area R C k = 44 then 1 else 0) := by
      unfold cap
      split <;> simp_all
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, h4,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    decide
  have hs : (∑ k, area R C k) ≤ 558 := hbase ▸ Finset.sum_le_sum (fun k _ => hcap k)
  have hx := area_split B R C hB hc
  have hm : (∑ i, exSum B R C i) ≤ 58 := by omega
  obtain ⟨hl, hr⟩ := high_control B R C hB hc hm
  let hc' := dual_cover B R C hc
  have hs' : (∑ k, area C R k) = ∑ k, area R C k := by simp [area, Nat.mul_comm]
  have hx' := area_split (dual B) C R hD hc'
  rw [hs'] at hx'
  have hm' : (∑ i, exSum (dual B) C R i) ≤ 58 := by omega
  obtain ⟨_, hr'⟩ := high_control (dual B) C R hD hc' hm'
  have hspent : (∑ k, (cap k - area R C k)) ≤ 8 := by
    have hh : (∑ k, area R C k) + (∑ k, (cap k - area R C k)) = 558 := by
      rw [← Finset.sum_add_distrib, ← hbase]
      exact Finset.sum_congr rfl (fun k _ => Nat.add_sub_of_le (hcap k))
    omega
  have hlarge (k : K) : 34 ≤ area R C k := by
    have hh : cap k - area R C k ≤ ∑ k, (cap k - area R C k) :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (cap j - area R C j)) (Finset.mem_univ k)
    have hck : 42 ≤ cap k := by unfold cap; split <;> omega
    omega
  choose sh hw using (fun k => (classify B R C hB hD hc k (ha k)).2 (hlarge k))
  have harea (k : K) : width false (sh k).val * width true (sh k).val = area R C k := by
    rw [(hw k).1, (hw k).2, area]
  have hshA : (∑ k, isAnchor (sh k).val) = 6 := by
    have hpt (k : K) : isAnchor (sh k).val = if area R C k = 44 then 1 else 0 := by
      have hh := (anchor_cost_check (sh k)).1
      by_cases h : area R C k = 44
      · rw [ite_eq_left h]
        simpa only [ite_eq_left ((harea k).trans h)] using hh
      · rw [ite_eq_right h]
        have hn : width false (sh k).val * width true (sh k).val ≠ 44 := fun h' => h ((harea k).symm.trans h')
        simpa only [ite_eq_right hn] using hh
    simp_rw [hpt, ← Finset.card_filter, h4]
  have hshC : (∑ k, cost (sh k).val) ≤ 8 := by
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
  have hshAI : (∑ k, (isAnchor (sh k).val : ℤ)) = 6 := by exact_mod_cast hshA
  have hshCI : (∑ k, (cost (sh k).val : ℤ)) ≤ 8 := by exact_mod_cast hshC
  have hpay : (∑ k, (payment false (sh k).val * ((C k).card : ℤ) +
      payment true (sh k).val * ((R k).card : ℤ))) ≤
      13 * slotBudget + 6 * anchorBudget + 8 * costBudget := by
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
    (h4 : (Finset.univ.filter (fun k => (R k).card * (C k).card = 44)).card = 6) : False := by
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

end AG25.Capped6


theorem AG25.Capped6 : (∀ (t : Fin 6) (R : Fin 13 → Finset (Fin 25)) (C : Fin 13 → Finset (Fin 30)), (∀ (k : Fin 13) (i : Fin 25), (i ∈ R k ↔ ∀ j ∈ C k, ((([34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688] : List ℕ).getD i.val 0).testBit j.val = false))) → (∀ (k : Fin 13) (j : Fin 30), (j ∈ C k ↔ (j.val / 5 ≠ t.val ∧ ∀ i ∈ R k, ((([34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688] : List ℕ).getD i.val 0).testBit j.val = false)))) → (∀ (i : Fin 25) (j : Fin 30), j.val / 5 ≠ t.val → ((([34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688] : List ℕ).getD i.val 0).testBit j.val = false) → ∃ k : Fin 13, i ∈ R k ∧ j ∈ C k) → (∀ k : Fin 13, (R k).card * (C k).card ≤ 44) → (Finset.univ.filter (fun k : Fin 13 => (R k).card * (C k).card = 44)).card ≠ 6) := by
  intro t R C hR hC hcover ha h4
  exact AG25.Capped6.raw_impossible t R C
    (fun k i hi => (hR k i).1 hi) (fun k j hj => ((hC k j).1 hj).1) hcover ha h4
