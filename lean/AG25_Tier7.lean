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

namespace AG25.Tier7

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
    ∀ e : Fin 61, scoreOK e.val (e.val*e.val) (806 * (e.val : ℤ)) = true := by decide +kernel

theorem high_check : ∀ e : Fin 61, 16 ≤ e.val →
    scoreOK e.val (e.val*e.val) (39999 - 806 * (60 - (e.val : ℤ))) = true := by decide +kernel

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
    (hc : GoodCover B R C) (hw : (∑ i, exSum B R C i) ≤ 60) :
    50 ≤ (∑ i, exSum B R C i) ∧ ∀ i, exSum B R C i ≤ 15 := by
  let e := exSum B R C
  let q := exQuad B R C
  have he54 (i : Ix) : e i ≤ 60 :=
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
    have hi9 : 16 ≤ e i := by dsimp [e]; omega
    have hs := scoreOK_sound (high_check ⟨e i, by have := he54 i; omega⟩ hi9)
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hs
    have hh : ∀ j : Ix, 1000 * score (e j) (q j) ≤ 806 * (e j : ℝ) -
        (if j = i then 8361 else 0) := by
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
    have hw' : ((∑ i, e i : ℕ) : ℝ) ≤ 60 := by exact_mod_cast hw
    linarith

def shapes : List (ℕ × ℕ) := [(4, 11), (11, 4), (6, 7), (7, 6), (4, 10), (5, 8), (8, 5), (10, 4), (3, 13), (13, 3), (3, 12), (4, 9), (6, 6), (9, 4), (12, 3), (5, 7), (7, 5), (3, 11), (11, 3), (2, 16), (4, 8), (8, 4), (16, 2)]

def coeffs : List ℤ := [-9678, 1936, 5423, 2933, 3772, 2017, 2548, 4210, 5635, 1839, 6420, 2099, 2397, 3709, 5152, 5946, 3239, 4155, 1839, 5607, 1705, 3153, 4700, 7940, -9678, 5423, 1936, 3772, 2933, 5217, 4414, 2752, 2062, 6420, 1839, 5990, 5396, 3419, 2506, 2110, 3684, 3198, 5607, 1995, 7940, 4485, 1936, 1705, 43164, -176, 1]

inductive CT where
  | leaf : CT
  | node : ℕ → ℤ → CT → CT → CT

def CT.find : CT → ℕ → ℤ
  | .leaf, _ => 0
  | .node k v l r, c => if c < k then l.find c else if c = k then v else r.find c

def CT.allB (f : ℤ → Bool) : CT → Bool
  | .leaf => true
  | .node _ v l r => f v && l.allB f && r.allB f

theorem CT.find_spec (f : ℤ → Bool) (h0 : f 0 = true) :
    ∀ (t : CT), t.allB f = true → ∀ c, f (t.find c) = true
  | .leaf, _, _ => by simpa [CT.find] using h0
  | .node k v l r, h, c => by
    simp only [CT.allB, Bool.and_eq_true] at h
    simp only [CT.find]
    split_ifs
    · exact CT.find_spec f h0 l h.1.2 c
    · exact h.1.1
    · exact CT.find_spec f h0 r h.2 c

def chargeTrees : List CT := [
  .leaf,
  .leaf,
  .leaf,
  (.node 4294967313 (-156) (.node 1114128 (-277) (.node 65553 (-103) (.node 4098 (-399) (.node 273 (159) (.node 33 (242) (.node 18 (-184) (.node 3 (-613) .leaf .leaf) .leaf) (.node 258 (-613) (.node 48 (613) .leaf .leaf) .leaf)) (.node 528 (-126) (.node 513 (-564) (.node 288 (-38) .leaf .leaf) .leaf) (.node 768 (-671) .leaf .leaf))) (.node 8193 (126) (.node 4353 (-158) (.node 4128 (613) (.node 4113 (-159) .leaf .leaf) .leaf) (.node 4608 (159) (.node 4368 (158) .leaf .leaf) .leaf)) (.node 12288 (603) (.node 8448 (-159) (.node 8208 (564) .leaf .leaf) .leaf) (.node 65538 (-532) .leaf .leaf)))) (.node 196608 (-370) (.node 69888 (-20) (.node 66048 (-474) (.node 65793 (-557) (.node 65568 (269) .leaf .leaf) .leaf) (.node 69648 (-78) (.node 69633 (119) .leaf .leaf) .leaf)) (.node 131088 (-22) (.node 131073 (-451) (.node 73728 (207) .leaf .leaf) .leaf) (.node 131328 (-451) .leaf .leaf))) (.node 1049088 (-613) (.node 1048833 (-126) (.node 1048608 (71) (.node 1048578 (-386) .leaf .leaf) .leaf) (.node 1048848 (-386) .leaf .leaf)) (.node 1052928 (-101) (.node 1052688 (71) (.node 1052673 (-101) .leaf .leaf) .leaf) (.node 1114113 (-305) .leaf .leaf))))) (.node 18874368 (-48) (.node 16777248 (-23) (.node 2101248 (-472) (.node 1179648 (-224) (.node 1118208 (-20) (.node 1114368 (-45) .leaf .leaf) .leaf) (.node 2097408 (-792) (.node 2097153 (-386) .leaf .leaf) .leaf)) (.node 16777218 (-275) (.node 3145728 (-715) (.node 2162688 (-305) .leaf .leaf) .leaf) (.node 16777233 (154) .leaf .leaf))) (.node 16785408 (464) (.node 16781328 (-15) (.node 16781313 (327) (.node 16777473 (-275) .leaf .leaf) .leaf) (.node 16781568 (-103) .leaf .leaf)) (.node 16908288 (-113) (.node 16843008 (-194) (.node 16842753 (-194) .leaf .leaf) .leaf) (.node 17825793 (-48) .leaf .leaf)))) (.node 268443648 (429) (.node 268435488 (487) (.node 33558528 (-81) (.node 33554688 (63) (.node 33554448 (-23) .leaf .leaf) .leaf) (.node 268435473 (58) (.node 268435458 (153) .leaf .leaf) .leaf)) (.node 268435968 (211) (.node 268435728 (-164) (.node 268435713 (33) .leaf .leaf) .leaf) (.node 268439568 (487) .leaf .leaf))) (.node 536870928 (361) (.node 269488128 (-55) (.node 268501008 (139) (.node 268500993 (234) .leaf .leaf) .leaf) (.node 285212673 (491) .leaf .leaf)) (.node 805306368 (235) (.node 536936448 (13) (.node 536875008 (361) .leaf .leaf) .leaf) (.node 4294967298 (-156) .leaf .leaf)))))) (.node 17592186044673 (-152) (.node 68719476768 (156) (.node 4296015873 (-98) (.node 4294971648 (-357) (.node 4294967568 (-158) (.node 4294967553 (-98) (.node 4294967328 (175) .leaf .leaf) .leaf) (.node 4294971408 (126) (.node 4294967808 (-638) .leaf .leaf) .leaf)) (.node 4295032848 (-75) (.node 4295032833 (-75) (.node 4294975488 (-223) .leaf .leaf) .leaf) (.node 4295033088 (-17) .leaf .leaf))) (.node 4563402768 (175) (.node 4296081408 (-17) (.node 4296016128 (-98) (.node 4296015888 (-465) .leaf .leaf) .leaf) (.node 4311744528 (182) .leaf .leaf)) (.node 68719476738 (-175) (.node 4580179968 (56) (.node 4563403008 (-221) .leaf .leaf) .leaf) (.node 68719476753 (156) .leaf .leaf)))) (.node 73014444288 (-98) (.node 68719542528 (-45) (.node 68719480833 (158) (.node 68719477008 (-129) (.node 68719476993 (-126) .leaf .leaf) .leaf) (.node 68719542273 (-175) (.node 68719484928 (-98) .leaf .leaf) .leaf)) (.node 68987912193 (30) (.node 68720590848 (-305) (.node 68720525313 (-386) .leaf .leaf) .leaf) (.node 68987912208 (30) .leaf .leaf))) (.node 1099511631888 (430) (.node 1099511627808 (7) (.node 1099511627778 (104) (.node 73014448128 (98) .leaf .leaf) .leaf) (.node 1099511628288 (-493) .leaf .leaf)) (.node 17592186044418 (-152) (.node 1168231104768 (-312) (.node 1099780067328 (304) .leaf .leaf) .leaf) (.node 17592186044433 (-472) .leaf .leaf))))) (.node 72057594040025088 (-247) (.node 281475245146128 (1) (.node 281474976710688 (127) (.node 17592186109953 (-71) (.node 17592186048768 (-661) (.node 17592186044928 (-94) .leaf .leaf) .leaf) (.node 281474976710658 (163) (.node 17592186110208 (-71) .leaf .leaf) .leaf)) (.node 281474976718848 (69) (.node 281474976714768 (69) (.node 281474976710913 (221) .leaf .leaf) .leaf) (.node 281474976776193 (244) .leaf .leaf))) (.node 72057594037927938 (-29) (.node 4503599627370753 (-411) (.node 4503599627370528 (43) (.node 281543696187393 (651) .leaf .leaf) .leaf) (.node 4503599627374608 (43) .leaf .leaf)) (.node 72057594037932033 (240) (.node 72057594037928193 (-474) (.node 72057594037927968 (-115) .leaf .leaf) .leaf) (.node 72057594037993728 (-393) .leaf .leaf)))) (.node 1152921508901814288 (-114) (.node 1152921504606851088 (-15) (.node 1152921504606847008 (-13) (.node 1152921504606846993 (361) (.node 72057594054705153 (140) .leaf .leaf) .leaf) (.node 1152921504606847248 (-38) (.node 1152921504606847233 (-520) .leaf .leaf) .leaf)) (.node 1152921504875282433 (121) (.node 1152921504623624208 (-15) (.node 1152921504607895808 (-580) .leaf .leaf) .leaf) (.node 1152921504875282448 (-139) .leaf .leaf))) (.node 19342813113834066795298848 (613) (.node 295147905179352825873 (-156) (.node 295147905179352825858 (-156) (.node 1152921573326323713 (305) .leaf .leaf) .leaf) (.node 19342813113834066795298833 (184) .leaf .leaf)) (.node 19342813113834066795302928 (613) (.node 19342813113834066795299088 (-38) (.node 19342813113834066795299073 (159) .leaf .leaf) .leaf) (.node 19342813113834066795307008 (555) .leaf .leaf))))))),
  (.node 4563402784 (-298) (.node 16777744 (-195) (.node 131089 (-645) (.node 8194 (441) (.node 4129 (162) (.node 784 (-350) (.node 289 (-299) (.node 274 (-162) .leaf .leaf) .leaf) (.node 4114 (299) (.node 1024 (-955) .leaf .leaf) .leaf)) (.node 4609 (-464) (.node 4384 (-244) (.node 4354 (244) .leaf .leaf) .leaf) (.node 4864 (-575) (.node 4624 (-362) .leaf .leaf) .leaf))) (.node 16384 (319) (.node 8704 (-470) (.node 8464 (464) (.node 8449 (362) .leaf .leaf) .leaf) (.node 12544 (-181) (.node 12304 (-100) .leaf .leaf) .leaf)) (.node 69664 (29) (.node 66049 (-380) (.node 65809 (-81) .leaf .leaf) .leaf) (.node 70144 (-383) .leaf .leaf)))) (.node 1179664 (-46) (.node 1049344 (-691) (.node 1048594 (-208) (.node 196624 (-564) (.node 131584 (-299) .leaf .leaf) .leaf) (.node 1049104 (-713) (.node 1048864 (-21) .leaf .leaf) .leaf)) (.node 1114129 (-127) (.node 1056784 (-165) (.node 1056769 (-9) .leaf .leaf) .leaf) (.node 1122304 (72) (.node 1118209 (74) .leaf .leaf) .leaf))) (.node 2162944 (-153) (.node 2097184 (-650) (.node 1183744 (155) (.node 1179904 (-587) .leaf .leaf) .leaf) (.node 2101504 (-237) (.node 2097409 (-234) .leaf .leaf) .leaf)) (.node 16777249 (3) (.node 3211264 (-440) (.node 3145729 (-522) .leaf .leaf) .leaf) (.node 16777729 (-39) .leaf .leaf))))) (.node 269549569 (99) (.node 33558784 (-172) (.node 17826049 (-411) (.node 16842784 (196) (.node 16789504 (487) (.node 16781314 (-184) .leaf .leaf) .leaf) (.node 16912384 (-22) (.node 16846849 (-103) .leaf .leaf) .leaf)) (.node 19922944 (-183) (.node 17891584 (-330) (.node 17829904 (2) .leaf .leaf) .leaf) (.node 33558544 (-175) (.node 33554434 (241) .leaf .leaf) .leaf))) (.node 268440064 (-488) (.node 268435714 (390) (.node 51380224 (-634) (.node 50331664 (-92) .leaf .leaf) .leaf) (.node 268439569 (36) (.node 268436224 (-477) .leaf .leaf) .leaf)) (.node 269484034 (18) (.node 268443904 (338) (.node 268443664 (335) .leaf .leaf) .leaf) (.node 269484304 (-147) .leaf .leaf)))) (.node 553648384 (-450) (.node 286265344 (-124) (.node 285212944 (-324) (.node 285212689 (-123) (.node 269615104 (180) .leaf .leaf) .leaf) (.node 285278224 (70) (.node 285213184 (-321) .leaf .leaf) .leaf)) (.node 536870929 (555) (.node 318767104 (-218) (.node 301993984 (-301) .leaf .leaf) .leaf) (.node 537919744 (-273) (.node 536879104 (209) .leaf .leaf) .leaf))) (.node 4311744544 (-287) (.node 805306369 (429) (.node 553713664 (-56) (.node 553652224 (292) .leaf .leaf) .leaf) (.node 4296081424 (-211) (.node 4294975744 (278) .leaf .leaf) .leaf)) (.node 4328521729 (157) (.node 4312797184 (331) (.node 4311745024 (-123) .leaf .leaf) .leaf) (.node 4328587264 (238) .leaf .leaf)))))) (.node 4503599627378944 (-106) (.node 17592186109969 (-264) (.node 68990009344 (-692) (.node 68720525314 (185) (.node 68719481344 (-278) (.node 68719477504 (-956) (.node 4563403009 (305) .leaf .leaf) .leaf) (.node 68719546384 (113) (.node 68719542274 (253) .leaf .leaf) .leaf)) (.node 68736262144 (-258) (.node 68721573904 (-566) (.node 68720533504 (-81) .leaf .leaf) .leaf) (.node 68987981824 (-13) (.node 68737302784 (-740) .leaf .leaf) .leaf))) (.node 1099780063264 (126) (.node 1099512676369 (-31) (.node 1099511636224 (539) (.node 69004689409 (-39) .leaf .leaf) .leaf) (.node 1099545182209 (417) (.node 1099528405504 (137) .leaf .leaf) .leaf)) (.node 17592186048544 (-164) (.node 17592186044704 (-990) (.node 17592186044434 (-346) .leaf .leaf) .leaf) (.node 17592186049024 (-2) .leaf .leaf)))) (.node 281474976780544 (394) (.node 17592219598864 (-800) (.node 17592187093249 (-288) (.node 17592186179584 (102) (.node 17592186175504 (-183) .leaf .leaf) .leaf) (.node 17592202825729 (278) (.node 17592187158784 (-206) .leaf .leaf) .leaf)) (.node 17660905521424 (-906) (.node 17592722919424 (-416) (.node 17592454483984 (-290) .leaf .leaf) .leaf) (.node 281474976715009 (313) (.node 281474976710914 (315) .leaf .leaf) .leaf))) (.node 281479271686144 (1055) (.node 281474978811904 (540) (.node 281474977824769 (109) (.node 281474977759744 (86) .leaf .leaf) .leaf) (.node 281475261923344 (-68) (.node 281474994536449 (366) .leaf .leaf) .leaf)) (.node 4503599627371264 (-921) (.node 4503599627370754 (-81) (.node 4503599627370529 (237) .leaf .leaf) .leaf) (.node 4503599627378704 (-109) .leaf .leaf))))) (.node 1152921504623624224 (-194) (.node 72057594037993474 (-215) (.node 4503599896854784 (-717) (.node 4503599644148224 (-765) (.node 4503599628419584 (-998) (.node 4503599628419344 (-591) .leaf .leaf) .leaf) (.node 4503599895805969 (111) (.node 4503599644151824 (-26) .leaf .leaf) .leaf)) (.node 4503600164241664 (-301) (.node 4503600164241409 (-16) (.node 4503599912587264 (-152) .leaf .leaf) .leaf) (.node 72057594037932544 (-550) (.node 72057594037928194 (141) .leaf .leaf) .leaf))) (.node 1152921504606851104 (-179) (.node 72057594038984704 (-353) (.node 72057594038059009 (-134) (.node 72057594037997584 (-158) .leaf .leaf) .leaf) (.node 1152921504606851074 (673) (.node 1152921504606846994 (483) .leaf .leaf) .leaf)) (.node 1152921504606912769 (23) (.node 1152921504606855184 (552) (.node 1152921504606855169 (682) .leaf .leaf) .leaf) (.node 1152921504607895584 (67) .leaf .leaf)))) (.node 18446744073709617184 (-250) (.node 1152921573326324224 (-1016) (.node 1152921504623632384 (-251) (.node 1152921504623624464 (-107) (.node 1152921504623624449 (280) .leaf .leaf) .leaf) (.node 1152921504875290624 (426) (.node 1152921504875282434 (709) .leaf .leaf) .leaf)) (.node 18446744073709552144 (-641) (.node 18446744073709552129 (-81) (.node 1152921573326328064 (-190) .leaf .leaf) .leaf) (.node 18446744073709563904 (41) .leaf .leaf))) (.node 19342813113834066795302929 (162) (.node 295147905179352834304 (278) (.node 18446744073977991184 (-27) (.node 18446744073726328834 (199) .leaf .leaf) .leaf) (.node 19342813113834066795298849 (807) (.node 1208925819614629174706194 (410) .leaf .leaf) .leaf)) (.node 19342813113834066795307264 (464) (.node 19342813113834066795307024 (377) (.node 19342813113834066795303424 (-362) .leaf .leaf) .leaf) (.node 309485009821345068724781824 (-984) .leaf .leaf)))))))]

theorem chargeTrees_length : chargeTrees.length = 5 := rfl

def width (side : Bool) (k : ℕ) : ℕ :=
  let ab := shapes.getD k (0,0)
  if side then ab.2 else ab.1

def isAnchor (k : ℕ) : ℕ := if k < 2 then 1 else 0
def costs : List ℕ := [0, 0, 0, 0, 2, 2, 2, 2, 3, 3, 6, 6, 6, 6, 6, 7, 7, 9, 9, 10, 10, 10, 10]
def cost (k : ℕ) : ℕ := costs.getD k 0

def tally (f : ℕ → ℕ) (xs : List ℕ) : ℕ := (xs.map f).sum
def widths (side : Bool) : List ℕ → ℕ := tally (width side)

def base (side : Bool) : ℤ := coeffs.getD (if side then 24 else 0) 0
def payment (side : Bool) (k : ℕ) : ℤ := coeffs.getD ((if side then 25 else 1) + k) 0
def slotBudget : ℤ := coeffs.getD 48 0
def anchorBudget : ℤ := coeffs.getD 49 0
def costBudget : ℤ := coeffs.getD 50 0

def charge (xs : List ℕ) : ℤ :=
  (chargeTrees.getD xs.length CT.leaf).find ((xs.map (fun k => (16 : ℕ)^k)).sum)

def signedCharge (side : Bool) (xs : List ℕ) : ℤ :=
  if side then charge xs else -charge xs

def chargePairs (side : Bool) (p : List ℕ) : List (ℕ × ℤ) :=
  (p.sublists.filter (fun q => decide (widths (!side) q ≤ 35))).map
    (fun q => (q.length, signedCharge side q))

def minCharge (side : Bool) (p : List ℕ) (r : ℕ) : ℤ :=
  if r ≤ 1 then 0 else
    (((chargePairs side p).filter (fun x => x.1 == r+1)).map Prod.snd).foldr min 100000

def enumProfile (side : Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _, _, _ => [[]]
  | n + 1, lo, cap, acap, ccap =>
      [] :: (List.range' lo (23-lo)).flatMap (fun k =>
        if width side k ≤ cap ∧ isAnchor k ≤ acap ∧ cost k ≤ ccap then
          (enumProfile side n k (cap-width side k) (acap - isAnchor k) (ccap - cost k)).map (List.cons k)
        else [])

def parts : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, e, _ => if e = 0 then [[]] else []
  | n+1, e, lo => if e = 0 then [[]] else
      (List.range' lo (e+1-lo)).flatMap (fun k => (parts n (e-k) k).map (List.cons k))

def profileOK (side : Bool) (p : List ℕ) : Bool :=
  let s := widths side p
  if 20 ≤ s ∧ tally isAnchor p ≤ 7 ∧ tally cost p ≤ 10 then
    let e := s-20
    (parts e e 1).all (fun qs =>
      scoreOK e (tally (fun r => r*r) qs)
        (base side + (p.map (payment side)).sum + (qs.map (minCharge side p)).sum))
  else true

def lowTable (side : Bool) : List ℤ := if side then [0, 0, -792, -1016, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else [0, 0, -651, -1055, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def lowAt (side : Bool) (r : ℕ) : ℤ := if r ≤ 1 then 0 else min 0 ((lowTable side).getD r 0)

def worstTable (side : Bool) : List ℤ := if side then [0, 613, 2403, 3374, 3717, 4359, 4822, 5252, 5673, 6098, 6537, 6917, 7369, 7719, 8180, 8509] else [0, 613, 2262, 3413, 3435, 4257, 4900, 5009, 5589, 6113, 6256, 6758, 7236, 7395, 7863, 8317]

def worstAt (side : Bool) (e : ℕ) : ℤ := (worstTable side).getD e 0

def ratioMin (side : Bool) (p : List ℕ) (e : ℕ) : ℤ :=
  (((chargePairs side p).filter (fun x => decide (3 ≤ x.1 ∧ x.1 ≤ e + 1))).map
    (fun x => x.2 / ((x.1 - 1 : ℕ) : ℤ))).foldr min 0

def quickOK (side : Bool) (p : List ℕ) : Bool :=
  decide (worstAt side (widths side p - 20) ≤ base side + (p.map (payment side)).sum) ||
  scoreOK (widths side p - 20) ((widths side p - 20) * (widths side p - 20))
    (base side + (p.map (payment side)).sum + ((widths side p - 20 : ℕ) : ℤ) * ratioMin side p (widths side p - 20))

def profileOK2 (side : Bool) (p : List ℕ) : Bool :=
  if 20 ≤ widths side p ∧ tally isAnchor p ≤ 7 ∧ tally cost p ≤ 10 then
    quickOK side p || profileOK side p
  else true

theorem lowAt_nonpos (side : Bool) (r : ℕ) : lowAt side r ≤ 0 := by
  unfold lowAt
  split
  · exact le_refl 0
  · exact min_le_left _ _

set_option maxRecDepth 100000 in
theorem lowCheck : ∀ side : Bool, ∀ r : Fin 4,
    (chargeTrees.getD (r.val+1) CT.leaf).allB
      (fun v => decide (lowAt side r.val ≤ if side then v else -v)) = true := by
  decide +kernel

theorem low_le_signed (side : Bool) (q : List ℕ) (r : ℕ) (hl : q.length = r + 1) :
    lowAt side r ≤ signedCharge side q := by
  have key : decide (lowAt side r ≤ if side then charge q else -charge q) = true := by
    unfold charge
    rw [hl]
    by_cases hm : r < 4
    · exact CT.find_spec (fun v => decide (lowAt side r ≤ if side then v else -v))
        (by cases side <;> simp [lowAt_nonpos]) _ (lowCheck side ⟨r, hm⟩) _
    · rw [List.getD_eq_default _ _ (by rw [chargeTrees_length]; omega)]
      cases side <;> simp [CT.find, lowAt_nonpos]
  have h := of_decide_eq_true key
  unfold signedCharge
  cases side <;> simpa using h

theorem foldr_min_ge (xs : List ℤ) (a c : ℤ) (h : ∀ x ∈ xs, c ≤ x) (ha : c ≤ a) :
    c ≤ xs.foldr min a := by
  induction xs with
  | nil => simpa using ha
  | cons y ys ih =>
    simp only [List.foldr_cons]
    exact le_min (h y (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem foldr_min_le_of_mem (xs : List ℤ) (a x : ℤ) (h : x ∈ xs) :
    xs.foldr min a ≤ x := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

theorem foldr_min_le_init (xs : List ℤ) (a : ℤ) : xs.foldr min a ≤ a := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldr_cons]
    exact (min_le_right _ _).trans ih

theorem lowAt_le_minCharge (side : Bool) (p : List ℕ) (r : ℕ) :
    lowAt side r ≤ minCharge side p r := by
  by_cases h : r ≤ 1
  · rw [minCharge, if_pos h, lowAt, if_pos h]
  · rw [minCharge, if_neg h]
    apply foldr_min_ge
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hy1, hy2⟩ := List.mem_filter.mp hy
      unfold chargePairs at hy1
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy1
      have hl : q.length = r + 1 := by simpa using hy2
      exact low_le_signed side q r hl
    · exact (lowAt_nonpos side r).trans (by norm_num)

theorem ratio_le (side : Bool) (p : List ℕ) (e r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ e) :
    (r : ℤ) * ratioMin side p e ≤ minCharge side p r := by
  have hG0 : ratioMin side p e ≤ 0 := foldr_min_le_init _ _
  by_cases hr : r ≤ 1
  · have hr1 : r = 1 := by omega
    subst hr1
    rw [minCharge, if_pos (le_refl 1)]
    simpa using hG0
  · rw [minCharge, if_neg hr]
    have hr0 : (0 : ℤ) ≤ (r : ℤ) := by positivity
    apply foldr_min_ge
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hy1, hy2⟩ := List.mem_filter.mp hy
      have hm : y.1 = r + 1 := by simpa using hy2
      have hmem : y.2 / ((y.1 - 1 : ℕ) : ℤ) ∈ (((chargePairs side p).filter
          (fun x => decide (3 ≤ x.1 ∧ x.1 ≤ e + 1))).map (fun x => x.2 / ((x.1 - 1 : ℕ) : ℤ))) :=
        List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨hy1, by simp; omega⟩, rfl⟩
      have hle := foldr_min_le_of_mem _ 0 _ hmem
      have hy1' : ((y.1 - 1 : ℕ) : ℤ) = (r : ℤ) := by rw [hm]; simp
      rw [hy1'] at hle
      calc (r : ℤ) * ratioMin side p e ≤ (r : ℤ) * (y.2 / (r : ℤ)) :=
            mul_le_mul_of_nonneg_left hle hr0
        _ ≤ y.2 := Int.mul_ediv_self_le (by omega)
    · have h := mul_le_mul_of_nonneg_left hG0 hr0
      rw [mul_zero] at h
      linarith

theorem ratio_sum_le (side : Bool) (p rs : List ℕ) (hpos : ∀ r ∈ rs, 0 < r) :
    ((rs.sum : ℕ) : ℤ) * ratioMin side p rs.sum ≤ (rs.map (minCharge side p)).sum := by
  have h : ∀ r ∈ rs, (r : ℤ) * ratioMin side p rs.sum ≤ minCharge side p r :=
    fun r hr => ratio_le side p rs.sum r (hpos r hr) (List.le_sum_of_mem hr)
  generalize ratioMin side p rs.sum = G at h ⊢
  clear hpos
  induction rs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons, Nat.cast_add, add_mul]
    have h1 := h x (by simp)
    have h2 := ih (fun r hr => h r (by simp [hr]))
    linarith

theorem tally_sq_le (rs : List ℕ) : tally (fun r => r*r) rs ≤ rs.sum * rs.sum := by
  induction rs with
  | nil => simp [tally]
  | cons x xs ih =>
    simp only [tally, List.map_cons, List.sum_cons] at ih ⊢
    have h2 : (x + xs.sum) * (x + xs.sum) = x * x + xs.sum * xs.sum + 2 * (x * xs.sum) := by ring
    rw [h2]
    linarith [Nat.zero_le (x * xs.sum)]

set_option maxRecDepth 100000 in
theorem worstCheck : ∀ side : Bool, ∀ e : Fin 16, ∀ qs ∈ parts e.val e.val 1,
    scoreOK e.val (tally (fun r => r*r) qs) (worstAt side e.val + (qs.map (lowAt side)).sum) = true := by
  decide +kernel

def checkFrom (side : Bool) (pre : List ℕ) (m lo cap acap ccap : ℕ) : Bool :=
  ((enumProfile side m lo cap acap ccap).map (fun t => pre ++ t)).all (profileOK2 side)

theorem checkFrom_split (side : Bool) (pre : List ℕ) (m lo cap acap ccap : ℕ)
    (h0 : profileOK2 side pre = true)
    (h : ∀ k, lo ≤ k → k < 23 → width side k ≤ cap → isAnchor k ≤ acap → cost k ≤ ccap →
      checkFrom side (pre ++ [k]) m k (cap - width side k) (acap - isAnchor k) (ccap - cost k) = true) :
    checkFrom side pre (m+1) lo cap acap ccap = true := by
  unfold checkFrom
  rw [enumProfile]
  simp only [List.map_cons, List.append_nil, List.all_cons, h0, Bool.true_and]
  rw [List.all_eq_true]
  intro x hx
  simp only [List.mem_map, List.mem_flatMap, List.mem_range'_1] at hx
  obtain ⟨t, ⟨k, ⟨hk1, hk2⟩, ht⟩, rfl⟩ := hx
  by_cases hw : width side k ≤ cap ∧ isAnchor k ≤ acap ∧ cost k ≤ ccap
  · rw [if_pos hw] at ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    have := List.all_eq_true.mp (h k hk1 (by omega) hw.1 hw.2.1 hw.2.2) (pre ++ [k] ++ u)
      (List.mem_map.mpr ⟨u, hu, rfl⟩)
    simpa using this
  · rw [if_neg hw] at ht
    simp at ht


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk8 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) 6 0 (((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) (((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) (((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk9 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [1]) 6 1 (((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 1) (((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 1) (((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk10 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) 6 2 (((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) (((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) (((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk11 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) 6 3 (((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) (((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) (((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk12 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) 6 4 (((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) (((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) (((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk13 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) 6 5 (((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) (((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 5) (((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk14 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [6]) 6 6 (((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 6) (((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 6) (((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk15 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [7]) 6 7 (((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 7) (((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 7) (((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk16 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [8]) 6 8 (((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 8) (((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 8) (((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk17 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [10]) 6 10 (((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 10) (((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 10) (((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk18 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [11]) 6 11 (((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 11) (((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 11) (((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk19 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [12]) 6 12 (((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 12) (((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 12) (((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk20 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [13]) 6 13 (((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 13) (((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 13) (((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk21 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [15]) 6 15 (((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 15) (((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 15) (((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk22 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [16]) 6 16 (((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 16) (((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 16) (((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk23 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [17]) 6 17 (((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 17) (((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 17) (((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk24 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [18]) 6 18 (((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 18) (((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 18) (((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk25 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [19]) 6 19 (((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 19) (((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 19) (((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk26 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [20]) 6 20 (((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 20) (((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 20) (((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk27 : checkFrom false ((((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [21]) 6 21 (((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 21) (((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 21) (((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk7 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) 7 0 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) = true :=
  checkFrom_split false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) 6 0 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk8
      · exact chk9
      · exact chk10
      · exact chk11
      · exact chk12
      · exact chk13
      · exact chk14
      · exact chk15
      · exact chk16
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk17
      · exact chk18
      · exact chk19
      · exact chk20
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk21
      · exact chk22
      · exact chk23
      · exact chk24
      · exact chk25
      · exact chk26
      · exact chk27
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk28 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [1]) 7 1 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 1) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 1) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk29 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) 7 2 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk30 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) 7 3 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk31 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) 7 4 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk32 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) 7 5 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 5) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk33 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [6]) 7 6 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 6) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 6) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk34 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [7]) 7 7 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 7) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 7) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk35 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [8]) 7 8 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 8) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 8) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk36 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [9]) 7 9 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 9) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 9) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk37 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [10]) 7 10 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 10) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 10) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk38 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [11]) 7 11 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 11) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 11) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk39 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [12]) 7 12 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 12) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 12) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk40 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [13]) 7 13 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 13) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 13) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk41 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [14]) 7 14 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 14) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 14) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk42 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [15]) 7 15 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 15) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 15) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk43 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [16]) 7 16 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 16) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 16) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk44 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [17]) 7 17 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 17) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 17) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk45 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [18]) 7 18 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 18) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 18) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk46 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [19]) 7 19 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 19) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 19) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk47 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [20]) 7 20 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 20) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 20) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk48 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [21]) 7 21 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) - width false 21) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 21) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk6 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) 8 0 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [0]) 7 0 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 0) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 0) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk7
      · exact chk28
      · exact chk29
      · exact chk30
      · exact chk31
      · exact chk32
      · exact chk33
      · exact chk34
      · exact chk35
      · exact chk36
      · exact chk37
      · exact chk38
      · exact chk39
      · exact chk40
      · exact chk41
      · exact chk42
      · exact chk43
      · exact chk44
      · exact chk45
      · exact chk46
      · exact chk47
      · exact chk48
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk49 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [1]) 8 1 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 1) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 1) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk51 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [2]) 7 2 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 2) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 2) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 2) - cost 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk52 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [3]) 7 3 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 3) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 3) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 2) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk53 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) 7 4 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 2) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk54 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [5]) 7 5 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 5) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 5) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 2) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk55 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [6]) 7 6 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 6) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 6) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 2) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk56 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [7]) 7 7 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 7) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 7) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 2) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk57 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [8]) 7 8 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 8) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 8) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 2) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk58 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [9]) 7 9 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 9) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 9) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 2) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk59 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [10]) 7 10 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 10) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 10) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 2) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk60 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [11]) 7 11 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 11) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 11) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 2) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk61 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [12]) 7 12 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 12) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 12) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 2) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk62 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [13]) 7 13 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 13) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 13) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 2) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk63 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [14]) 7 14 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 14) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 14) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 2) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk64 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [15]) 7 15 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 15) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 15) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 2) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk65 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [16]) 7 16 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 16) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 16) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 2) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk66 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [17]) 7 17 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 17) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 17) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 2) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk67 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [18]) 7 18 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 18) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 18) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 2) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk68 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [19]) 7 19 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 19) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 19) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 2) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk69 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [20]) 7 20 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 20) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 20) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 2) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk70 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [21]) 7 21 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) - width false 21) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 21) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 2) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk50 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) 8 2 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 2) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [2]) 7 2 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 2) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk51
      · exact chk52
      · exact chk53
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
      · exact chk67
      · exact chk68
      · exact chk69
      · exact chk70
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk72 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [3]) 7 3 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 3) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 3) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 3) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk73 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [4]) 7 4 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 4) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 4) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk74 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [5]) 7 5 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 5) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 5) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk75 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [6]) 7 6 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 6) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 6) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk76 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [7]) 7 7 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 7) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 7) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk77 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [8]) 7 8 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 8) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 8) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk78 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [10]) 7 10 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 10) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 10) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk79 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [11]) 7 11 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 11) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 11) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk80 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [12]) 7 12 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 12) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 12) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk81 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [13]) 7 13 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 13) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 13) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk82 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [14]) 7 14 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 14) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 14) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk83 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [15]) 7 15 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 15) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 15) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk84 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [16]) 7 16 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 16) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 16) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk85 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [17]) 7 17 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 17) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 17) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk86 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [18]) 7 18 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 18) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 18) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk87 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [19]) 7 19 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 19) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 19) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk88 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [20]) 7 20 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 20) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 20) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk89 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [21]) 7 21 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) - width false 21) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 21) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk71 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) 8 3 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 3) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [3]) 7 3 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 3) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk72
      · exact chk73
      · exact chk74
      · exact chk75
      · exact chk76
      · exact chk77
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk78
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
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk91 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [4]) 7 4 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 4) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 4) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 4) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk92 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [5]) 7 5 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 5) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 5) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 4) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk93 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [6]) 7 6 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 6) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 6) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 4) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk94 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [7]) 7 7 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 7) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 7) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 4) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk95 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [8]) 7 8 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 8) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 8) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 4) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk96 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [9]) 7 9 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 9) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 9) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 4) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk97 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [10]) 7 10 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 10) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 10) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 4) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk98 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [11]) 7 11 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 11) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 11) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 4) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk99 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [12]) 7 12 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 12) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 12) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 4) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk100 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [13]) 7 13 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 13) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 13) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 4) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk101 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [14]) 7 14 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 14) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 14) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 4) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk102 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [15]) 7 15 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 15) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 15) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 4) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk103 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [16]) 7 16 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) - width false 16) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 16) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 4) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk90 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) 8 4 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 4) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [4]) 7 4 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 4) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 4) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk91
      · exact chk92
      · exact chk93
      · exact chk94
      · exact chk95
      · exact chk96
      · exact chk97
      · exact chk98
      · exact chk99
      · exact chk100
      · exact chk101
      · exact chk102
      · exact chk103
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk105 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) ++ [5]) 7 5 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) - width false 5) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 5) - isAnchor 5) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 5) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk106 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) ++ [6]) 7 6 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) - width false 6) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 5) - isAnchor 6) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 5) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk107 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) ++ [7]) 7 7 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) - width false 7) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 5) - isAnchor 7) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 5) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk108 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) ++ [8]) 7 8 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) - width false 8) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 5) - isAnchor 8) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 5) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk109 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) ++ [9]) 7 9 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) - width false 9) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 5) - isAnchor 9) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 5) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk110 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) ++ [10]) 7 10 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) - width false 10) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 5) - isAnchor 10) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 5) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk111 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) ++ [11]) 7 11 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) - width false 11) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 5) - isAnchor 11) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 5) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk112 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) ++ [12]) 7 12 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) - width false 12) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 5) - isAnchor 12) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 5) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk113 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) ++ [13]) 7 13 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) - width false 13) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 5) - isAnchor 13) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 5) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk114 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) ++ [14]) 7 14 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) - width false 14) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 5) - isAnchor 14) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 5) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk115 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) ++ [15]) 7 15 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) - width false 15) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 5) - isAnchor 15) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 5) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk116 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) ++ [16]) 7 16 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) - width false 16) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 5) - isAnchor 16) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 5) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk104 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) 8 5 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 5) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 5) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [5]) 7 5 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 5) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 5) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 5) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk105
      · exact chk106
      · exact chk107
      · exact chk108
      · exact chk109
      · exact chk110
      · exact chk111
      · exact chk112
      · exact chk113
      · exact chk114
      · exact chk115
      · exact chk116
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk117 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [6]) 8 6 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 6) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 6) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk118 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [7]) 8 7 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 7) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 7) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk119 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [8]) 8 8 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 8) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 8) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk121 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [9]) ++ [10]) 7 10 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 9) - width false 10) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 9) - isAnchor 10) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 9) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk122 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [9]) ++ [11]) 7 11 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 9) - width false 11) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 9) - isAnchor 11) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 9) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk123 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [9]) ++ [12]) 7 12 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 9) - width false 12) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 9) - isAnchor 12) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 9) - cost 12) = true :=
  checkFrom_split false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [9]) ++ [12]) 6 12 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 9) - width false 12) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 9) - isAnchor 12) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 9) - cost 12) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk124 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [9]) ++ [15]) 7 15 ((((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 9) - width false 15) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 9) - isAnchor 15) ((((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 9) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk120 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [9]) 8 9 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 9) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 9) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 9) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [9]) 7 9 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 9) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 9) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 9) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk121
      · exact chk122
      · exact chk123
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk124
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk125 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [10]) 8 10 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 10) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 10) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk126 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [11]) 8 11 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 11) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 11) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk127 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [12]) 8 12 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 12) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 12) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk128 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [13]) 8 13 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 13) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 13) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk129 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [14]) 8 14 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 14) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 14) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk130 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [15]) 8 15 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 15) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 15) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk131 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [16]) 8 16 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 16) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 16) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk132 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [17]) 8 17 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 17) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 17) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk133 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [18]) 8 18 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 18) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 18) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk134 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [19]) 8 19 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 19) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 19) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk135 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [20]) 8 20 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 20) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 20) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk136 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [21]) 8 21 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 21) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 21) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk137 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) ++ [22]) 8 22 (((((35 - width false 0) - width false 0) - width false 0) - width false 0) - width false 22) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 22) (((((10 - cost 0) - cost 0) - cost 0) - cost 0) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk5 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) 9 0 ((((35 - width false 0) - width false 0) - width false 0) - width false 0) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) ((((10 - cost 0) - cost 0) - cost 0) - cost 0) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [0]) 8 0 ((((35 - width false 0) - width false 0) - width false 0) - width false 0) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 0) ((((10 - cost 0) - cost 0) - cost 0) - cost 0) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk6
      · exact chk49
      · exact chk50
      · exact chk71
      · exact chk90
      · exact chk104
      · exact chk117
      · exact chk118
      · exact chk119
      · exact chk120
      · exact chk125
      · exact chk126
      · exact chk127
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
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk138 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [1]) 9 1 ((((35 - width false 0) - width false 0) - width false 0) - width false 1) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 1) ((((10 - cost 0) - cost 0) - cost 0) - cost 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk140 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [2]) 8 2 (((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 2) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 2) (((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk141 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [3]) 8 3 (((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 3) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 3) (((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk143 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [4]) 7 4 ((((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 4) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 4) ((((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 4) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk144 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [5]) 7 5 ((((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 5) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 5) ((((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 4) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk145 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [6]) 7 6 ((((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 6) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 6) ((((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 4) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk146 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [7]) 7 7 ((((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 7) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 7) ((((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 4) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk147 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [8]) 7 8 ((((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 8) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 8) ((((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 4) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk148 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [9]) 7 9 ((((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 9) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 9) ((((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 4) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk149 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [10]) 7 10 ((((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 10) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 10) ((((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 4) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk150 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [11]) 7 11 ((((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 11) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 11) ((((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 4) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk151 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [12]) 7 12 ((((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 12) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 12) ((((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 4) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk152 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [13]) 7 13 ((((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 13) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 13) ((((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 4) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk153 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [14]) 7 14 ((((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 14) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 14) ((((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 4) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk154 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [15]) 7 15 ((((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 15) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 15) ((((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 4) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk155 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [16]) 7 16 ((((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) - width false 16) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 16) ((((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 4) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk142 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) 8 4 (((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) (((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 4) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [4]) 7 4 (((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 4) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) (((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 4) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · exact chk153
      · exact chk154
      · exact chk155
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk156 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [5]) 8 5 (((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 5) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 5) (((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk157 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [6]) 8 6 (((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 6) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 6) (((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk158 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [7]) 8 7 (((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 7) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 7) (((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk159 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [8]) 8 8 (((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 8) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 8) (((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk160 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [9]) 8 9 (((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 9) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 9) (((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk161 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [10]) 8 10 (((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 10) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 10) (((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk162 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [11]) 8 11 (((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 11) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 11) (((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk163 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [12]) 8 12 (((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 12) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 12) (((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk164 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [13]) 8 13 (((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 13) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 13) (((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk165 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [14]) 8 14 (((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 14) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 14) (((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk166 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [15]) 8 15 (((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 15) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 15) (((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk167 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [16]) 8 16 (((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 16) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 16) (((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk168 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [17]) 8 17 (((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 17) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 17) (((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk169 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [18]) 8 18 (((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 18) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 18) (((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk170 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [19]) 8 19 (((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 19) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 19) (((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk171 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [20]) 8 20 (((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 20) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 20) (((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk172 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [21]) 8 21 (((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 21) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 21) (((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk173 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [22]) 8 22 (((((35 - width false 0) - width false 0) - width false 0) - width false 2) - width false 22) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 22) (((((10 - cost 0) - cost 0) - cost 0) - cost 2) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk139 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) 9 2 ((((35 - width false 0) - width false 0) - width false 0) - width false 2) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) ((((10 - cost 0) - cost 0) - cost 0) - cost 2) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [2]) 8 2 ((((35 - width false 0) - width false 0) - width false 0) - width false 2) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 2) ((((10 - cost 0) - cost 0) - cost 0) - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk140
      · exact chk141
      · exact chk142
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
      · exact chk168
      · exact chk169
      · exact chk170
      · exact chk171
      · exact chk172
      · exact chk173
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk175 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [3]) 8 3 (((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 3) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 3) (((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk176 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [4]) 8 4 (((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 4) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 4) (((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk178 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [5]) ++ [5]) 7 5 ((((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 5) - width false 5) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 5) - isAnchor 5) ((((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 5) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk179 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [5]) ++ [6]) 7 6 ((((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 5) - width false 6) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 5) - isAnchor 6) ((((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 5) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk180 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [5]) ++ [7]) 7 7 ((((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 5) - width false 7) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 5) - isAnchor 7) ((((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 5) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk181 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [5]) ++ [8]) 7 8 ((((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 5) - width false 8) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 5) - isAnchor 8) ((((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 5) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk182 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [5]) ++ [10]) 7 10 ((((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 5) - width false 10) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 5) - isAnchor 10) ((((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 5) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk183 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [5]) ++ [11]) 7 11 ((((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 5) - width false 11) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 5) - isAnchor 11) ((((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 5) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk184 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [5]) ++ [12]) 7 12 ((((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 5) - width false 12) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 5) - isAnchor 12) ((((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 5) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk185 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [5]) ++ [13]) 7 13 ((((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 5) - width false 13) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 5) - isAnchor 13) ((((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 5) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk186 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [5]) ++ [15]) 7 15 ((((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 5) - width false 15) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 5) - isAnchor 15) ((((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 5) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk187 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [5]) ++ [16]) 7 16 ((((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 5) - width false 16) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 5) - isAnchor 16) ((((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 5) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk177 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [5]) 8 5 (((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 5) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 5) (((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 5) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [5]) 7 5 (((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 5) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 5) (((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 5) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk178
      · exact chk179
      · exact chk180
      · exact chk181
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk182
      · exact chk183
      · exact chk184
      · exact chk185
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk186
      · exact chk187
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk188 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [6]) 8 6 (((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 6) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 6) (((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk189 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [7]) 8 7 (((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 7) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 7) (((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk190 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [8]) 8 8 (((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 8) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 8) (((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk191 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [9]) 8 9 (((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 9) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 9) (((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk192 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [10]) 8 10 (((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 10) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 10) (((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk193 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [11]) 8 11 (((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 11) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 11) (((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk194 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [12]) 8 12 (((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 12) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 12) (((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk195 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [13]) 8 13 (((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 13) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 13) (((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk196 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [14]) 8 14 (((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 14) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 14) (((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk197 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [15]) 8 15 (((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 15) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 15) (((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk198 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [16]) 8 16 (((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 16) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 16) (((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk199 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [17]) 8 17 (((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 17) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 17) (((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk200 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [18]) 8 18 (((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 18) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 18) (((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk201 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [19]) 8 19 (((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 19) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 19) (((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk202 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [20]) 8 20 (((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 20) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 20) (((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk203 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [21]) 8 21 (((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 21) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 21) (((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk204 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) ++ [22]) 8 22 (((((35 - width false 0) - width false 0) - width false 0) - width false 3) - width false 22) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 22) (((((10 - cost 0) - cost 0) - cost 0) - cost 3) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk174 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) 9 3 ((((35 - width false 0) - width false 0) - width false 0) - width false 3) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) ((((10 - cost 0) - cost 0) - cost 0) - cost 3) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [3]) 8 3 ((((35 - width false 0) - width false 0) - width false 0) - width false 3) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 3) ((((10 - cost 0) - cost 0) - cost 0) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk175
      · exact chk176
      · exact chk177
      · exact chk188
      · exact chk189
      · exact chk190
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
      · exact chk203
      · exact chk204
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk207 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [4]) ++ [4]) 7 4 ((((((35 - width false 0) - width false 0) - width false 0) - width false 4) - width false 4) - width false 4) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 4) ((((((10 - cost 0) - cost 0) - cost 0) - cost 4) - cost 4) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk208 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [4]) ++ [5]) 7 5 ((((((35 - width false 0) - width false 0) - width false 0) - width false 4) - width false 4) - width false 5) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 5) ((((((10 - cost 0) - cost 0) - cost 0) - cost 4) - cost 4) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk209 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [4]) ++ [6]) 7 6 ((((((35 - width false 0) - width false 0) - width false 0) - width false 4) - width false 4) - width false 6) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 6) ((((((10 - cost 0) - cost 0) - cost 0) - cost 4) - cost 4) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk210 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [4]) ++ [7]) 7 7 ((((((35 - width false 0) - width false 0) - width false 0) - width false 4) - width false 4) - width false 7) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 7) ((((((10 - cost 0) - cost 0) - cost 0) - cost 4) - cost 4) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk211 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [4]) ++ [8]) 7 8 ((((((35 - width false 0) - width false 0) - width false 0) - width false 4) - width false 4) - width false 8) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 8) ((((((10 - cost 0) - cost 0) - cost 0) - cost 4) - cost 4) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk212 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [4]) ++ [9]) 7 9 ((((((35 - width false 0) - width false 0) - width false 0) - width false 4) - width false 4) - width false 9) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 9) ((((((10 - cost 0) - cost 0) - cost 0) - cost 4) - cost 4) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk213 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [4]) ++ [10]) 7 10 ((((((35 - width false 0) - width false 0) - width false 0) - width false 4) - width false 4) - width false 10) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 10) ((((((10 - cost 0) - cost 0) - cost 0) - cost 4) - cost 4) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk214 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [4]) ++ [11]) 7 11 ((((((35 - width false 0) - width false 0) - width false 0) - width false 4) - width false 4) - width false 11) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 11) ((((((10 - cost 0) - cost 0) - cost 0) - cost 4) - cost 4) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk215 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [4]) ++ [12]) 7 12 ((((((35 - width false 0) - width false 0) - width false 0) - width false 4) - width false 4) - width false 12) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 12) ((((((10 - cost 0) - cost 0) - cost 0) - cost 4) - cost 4) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk216 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [4]) ++ [13]) 7 13 ((((((35 - width false 0) - width false 0) - width false 0) - width false 4) - width false 4) - width false 13) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 13) ((((((10 - cost 0) - cost 0) - cost 0) - cost 4) - cost 4) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk217 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [4]) ++ [14]) 7 14 ((((((35 - width false 0) - width false 0) - width false 0) - width false 4) - width false 4) - width false 14) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 14) ((((((10 - cost 0) - cost 0) - cost 0) - cost 4) - cost 4) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk206 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [4]) 8 4 (((((35 - width false 0) - width false 0) - width false 0) - width false 4) - width false 4) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 4) (((((10 - cost 0) - cost 0) - cost 0) - cost 4) - cost 4) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [4]) 7 4 (((((35 - width false 0) - width false 0) - width false 0) - width false 4) - width false 4) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 4) (((((10 - cost 0) - cost 0) - cost 0) - cost 4) - cost 4) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk207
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
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk218 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [5]) 8 5 (((((35 - width false 0) - width false 0) - width false 0) - width false 4) - width false 5) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 5) (((((10 - cost 0) - cost 0) - cost 0) - cost 4) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk219 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [6]) 8 6 (((((35 - width false 0) - width false 0) - width false 0) - width false 4) - width false 6) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 6) (((((10 - cost 0) - cost 0) - cost 0) - cost 4) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk220 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [7]) 8 7 (((((35 - width false 0) - width false 0) - width false 0) - width false 4) - width false 7) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 7) (((((10 - cost 0) - cost 0) - cost 0) - cost 4) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk221 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [8]) 8 8 (((((35 - width false 0) - width false 0) - width false 0) - width false 4) - width false 8) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 8) (((((10 - cost 0) - cost 0) - cost 0) - cost 4) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk222 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [9]) 8 9 (((((35 - width false 0) - width false 0) - width false 0) - width false 4) - width false 9) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 9) (((((10 - cost 0) - cost 0) - cost 0) - cost 4) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk223 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [10]) 8 10 (((((35 - width false 0) - width false 0) - width false 0) - width false 4) - width false 10) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 10) (((((10 - cost 0) - cost 0) - cost 0) - cost 4) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk224 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [11]) 8 11 (((((35 - width false 0) - width false 0) - width false 0) - width false 4) - width false 11) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 11) (((((10 - cost 0) - cost 0) - cost 0) - cost 4) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk225 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [12]) 8 12 (((((35 - width false 0) - width false 0) - width false 0) - width false 4) - width false 12) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 12) (((((10 - cost 0) - cost 0) - cost 0) - cost 4) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk226 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [13]) 8 13 (((((35 - width false 0) - width false 0) - width false 0) - width false 4) - width false 13) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 13) (((((10 - cost 0) - cost 0) - cost 0) - cost 4) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk227 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [14]) 8 14 (((((35 - width false 0) - width false 0) - width false 0) - width false 4) - width false 14) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 14) (((((10 - cost 0) - cost 0) - cost 0) - cost 4) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk228 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [15]) 8 15 (((((35 - width false 0) - width false 0) - width false 0) - width false 4) - width false 15) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 15) (((((10 - cost 0) - cost 0) - cost 0) - cost 4) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk229 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) ++ [16]) 8 16 (((((35 - width false 0) - width false 0) - width false 0) - width false 4) - width false 16) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 16) (((((10 - cost 0) - cost 0) - cost 0) - cost 4) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk205 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) 9 4 ((((35 - width false 0) - width false 0) - width false 0) - width false 4) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) ((((10 - cost 0) - cost 0) - cost 0) - cost 4) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [4]) 8 4 ((((35 - width false 0) - width false 0) - width false 0) - width false 4) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 4) ((((10 - cost 0) - cost 0) - cost 0) - cost 4) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk206
      · exact chk218
      · exact chk219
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
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk230 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [5]) 9 5 ((((35 - width false 0) - width false 0) - width false 0) - width false 5) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 5) ((((10 - cost 0) - cost 0) - cost 0) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk231 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [6]) 9 6 ((((35 - width false 0) - width false 0) - width false 0) - width false 6) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 6) ((((10 - cost 0) - cost 0) - cost 0) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk232 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [7]) 9 7 ((((35 - width false 0) - width false 0) - width false 0) - width false 7) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 7) ((((10 - cost 0) - cost 0) - cost 0) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk233 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [8]) 9 8 ((((35 - width false 0) - width false 0) - width false 0) - width false 8) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 8) ((((10 - cost 0) - cost 0) - cost 0) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk234 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [9]) 9 9 ((((35 - width false 0) - width false 0) - width false 0) - width false 9) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 9) ((((10 - cost 0) - cost 0) - cost 0) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk235 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [10]) 9 10 ((((35 - width false 0) - width false 0) - width false 0) - width false 10) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 10) ((((10 - cost 0) - cost 0) - cost 0) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk236 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [11]) 9 11 ((((35 - width false 0) - width false 0) - width false 0) - width false 11) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 11) ((((10 - cost 0) - cost 0) - cost 0) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk237 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [12]) 9 12 ((((35 - width false 0) - width false 0) - width false 0) - width false 12) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 12) ((((10 - cost 0) - cost 0) - cost 0) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk238 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [13]) 9 13 ((((35 - width false 0) - width false 0) - width false 0) - width false 13) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 13) ((((10 - cost 0) - cost 0) - cost 0) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk239 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [14]) 9 14 ((((35 - width false 0) - width false 0) - width false 0) - width false 14) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 14) ((((10 - cost 0) - cost 0) - cost 0) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk240 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [15]) 9 15 ((((35 - width false 0) - width false 0) - width false 0) - width false 15) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 15) ((((10 - cost 0) - cost 0) - cost 0) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk241 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [16]) 9 16 ((((35 - width false 0) - width false 0) - width false 0) - width false 16) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 16) ((((10 - cost 0) - cost 0) - cost 0) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk242 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [17]) 9 17 ((((35 - width false 0) - width false 0) - width false 0) - width false 17) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 17) ((((10 - cost 0) - cost 0) - cost 0) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk243 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [18]) 9 18 ((((35 - width false 0) - width false 0) - width false 0) - width false 18) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 18) ((((10 - cost 0) - cost 0) - cost 0) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk244 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [19]) 9 19 ((((35 - width false 0) - width false 0) - width false 0) - width false 19) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 19) ((((10 - cost 0) - cost 0) - cost 0) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk245 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [20]) 9 20 ((((35 - width false 0) - width false 0) - width false 0) - width false 20) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 20) ((((10 - cost 0) - cost 0) - cost 0) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk246 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [21]) 9 21 ((((35 - width false 0) - width false 0) - width false 0) - width false 21) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 21) ((((10 - cost 0) - cost 0) - cost 0) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk247 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [0]) ++ [22]) 9 22 ((((35 - width false 0) - width false 0) - width false 0) - width false 22) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) - isAnchor 22) ((((10 - cost 0) - cost 0) - cost 0) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk4 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [0]) 10 0 (((35 - width false 0) - width false 0) - width false 0) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) (((10 - cost 0) - cost 0) - cost 0) = true :=
  checkFrom_split false ((([] ++ [0]) ++ [0]) ++ [0]) 9 0 (((35 - width false 0) - width false 0) - width false 0) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) (((10 - cost 0) - cost 0) - cost 0) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk5
      · exact chk138
      · exact chk139
      · exact chk174
      · exact chk205
      · exact chk230
      · exact chk231
      · exact chk232
      · exact chk233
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
      · exact chk247
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk249 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [1]) 9 1 ((((35 - width false 0) - width false 0) - width false 1) - width false 1) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 1) ((((10 - cost 0) - cost 0) - cost 1) - cost 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk250 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [2]) 9 2 ((((35 - width false 0) - width false 0) - width false 1) - width false 2) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 2) ((((10 - cost 0) - cost 0) - cost 1) - cost 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk253 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [1]) ++ [3]) ++ [3]) ++ [19]) 7 19 ((((((35 - width false 0) - width false 0) - width false 1) - width false 3) - width false 3) - width false 19) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 19) ((((((10 - cost 0) - cost 0) - cost 1) - cost 3) - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk252 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [1]) ++ [3]) ++ [3]) 8 3 (((((35 - width false 0) - width false 0) - width false 1) - width false 3) - width false 3) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 3) (((((10 - cost 0) - cost 0) - cost 1) - cost 3) - cost 3) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [0]) ++ [1]) ++ [3]) ++ [3]) 7 3 (((((35 - width false 0) - width false 0) - width false 1) - width false 3) - width false 3) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 3) (((((10 - cost 0) - cost 0) - cost 1) - cost 3) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk253
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk254 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [1]) ++ [3]) ++ [4]) 8 4 (((((35 - width false 0) - width false 0) - width false 1) - width false 3) - width false 4) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 4) (((((10 - cost 0) - cost 0) - cost 1) - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk255 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [1]) ++ [3]) ++ [5]) 8 5 (((((35 - width false 0) - width false 0) - width false 1) - width false 3) - width false 5) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 5) (((((10 - cost 0) - cost 0) - cost 1) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk256 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [1]) ++ [3]) ++ [6]) 8 6 (((((35 - width false 0) - width false 0) - width false 1) - width false 3) - width false 6) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 6) (((((10 - cost 0) - cost 0) - cost 1) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk257 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [1]) ++ [3]) ++ [8]) 8 8 (((((35 - width false 0) - width false 0) - width false 1) - width false 3) - width false 8) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 8) (((((10 - cost 0) - cost 0) - cost 1) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk258 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [1]) ++ [3]) ++ [10]) 8 10 (((((35 - width false 0) - width false 0) - width false 1) - width false 3) - width false 10) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 10) (((((10 - cost 0) - cost 0) - cost 1) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk259 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [1]) ++ [3]) ++ [11]) 8 11 (((((35 - width false 0) - width false 0) - width false 1) - width false 3) - width false 11) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 11) (((((10 - cost 0) - cost 0) - cost 1) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk260 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [1]) ++ [3]) ++ [12]) 8 12 (((((35 - width false 0) - width false 0) - width false 1) - width false 3) - width false 12) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 12) (((((10 - cost 0) - cost 0) - cost 1) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk261 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [1]) ++ [3]) ++ [13]) 8 13 (((((35 - width false 0) - width false 0) - width false 1) - width false 3) - width false 13) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 13) (((((10 - cost 0) - cost 0) - cost 1) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk262 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [1]) ++ [3]) ++ [15]) 8 15 (((((35 - width false 0) - width false 0) - width false 1) - width false 3) - width false 15) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 15) (((((10 - cost 0) - cost 0) - cost 1) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk263 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [1]) ++ [3]) ++ [16]) 8 16 (((((35 - width false 0) - width false 0) - width false 1) - width false 3) - width false 16) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 16) (((((10 - cost 0) - cost 0) - cost 1) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk264 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [1]) ++ [3]) ++ [17]) 8 17 (((((35 - width false 0) - width false 0) - width false 1) - width false 3) - width false 17) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 17) (((((10 - cost 0) - cost 0) - cost 1) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk265 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [1]) ++ [3]) ++ [19]) 8 19 (((((35 - width false 0) - width false 0) - width false 1) - width false 3) - width false 19) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 19) (((((10 - cost 0) - cost 0) - cost 1) - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk266 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [1]) ++ [3]) ++ [20]) 8 20 (((((35 - width false 0) - width false 0) - width false 1) - width false 3) - width false 20) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 20) (((((10 - cost 0) - cost 0) - cost 1) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk267 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [1]) ++ [3]) ++ [21]) 8 21 (((((35 - width false 0) - width false 0) - width false 1) - width false 3) - width false 21) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 21) (((((10 - cost 0) - cost 0) - cost 1) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk251 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [3]) 9 3 ((((35 - width false 0) - width false 0) - width false 1) - width false 3) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 3) ((((10 - cost 0) - cost 0) - cost 1) - cost 3) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [3]) 8 3 ((((35 - width false 0) - width false 0) - width false 1) - width false 3) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 3) ((((10 - cost 0) - cost 0) - cost 1) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk252
      · exact chk254
      · exact chk255
      · exact chk256
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk257
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk258
      · exact chk259
      · exact chk260
      · exact chk261
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk262
      · exact chk263
      · exact chk264
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk265
      · exact chk266
      · exact chk267
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk268 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [4]) 9 4 ((((35 - width false 0) - width false 0) - width false 1) - width false 4) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 4) ((((10 - cost 0) - cost 0) - cost 1) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk269 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [5]) 9 5 ((((35 - width false 0) - width false 0) - width false 1) - width false 5) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 5) ((((10 - cost 0) - cost 0) - cost 1) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk270 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [6]) 9 6 ((((35 - width false 0) - width false 0) - width false 1) - width false 6) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 6) ((((10 - cost 0) - cost 0) - cost 1) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk271 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [7]) 9 7 ((((35 - width false 0) - width false 0) - width false 1) - width false 7) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 7) ((((10 - cost 0) - cost 0) - cost 1) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk272 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [8]) 9 8 ((((35 - width false 0) - width false 0) - width false 1) - width false 8) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 8) ((((10 - cost 0) - cost 0) - cost 1) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk273 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [9]) 9 9 ((((35 - width false 0) - width false 0) - width false 1) - width false 9) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 9) ((((10 - cost 0) - cost 0) - cost 1) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk274 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [10]) 9 10 ((((35 - width false 0) - width false 0) - width false 1) - width false 10) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 10) ((((10 - cost 0) - cost 0) - cost 1) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk275 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [11]) 9 11 ((((35 - width false 0) - width false 0) - width false 1) - width false 11) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 11) ((((10 - cost 0) - cost 0) - cost 1) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk276 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [12]) 9 12 ((((35 - width false 0) - width false 0) - width false 1) - width false 12) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 12) ((((10 - cost 0) - cost 0) - cost 1) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk277 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [13]) 9 13 ((((35 - width false 0) - width false 0) - width false 1) - width false 13) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 13) ((((10 - cost 0) - cost 0) - cost 1) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk278 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [14]) 9 14 ((((35 - width false 0) - width false 0) - width false 1) - width false 14) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 14) ((((10 - cost 0) - cost 0) - cost 1) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk279 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [15]) 9 15 ((((35 - width false 0) - width false 0) - width false 1) - width false 15) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 15) ((((10 - cost 0) - cost 0) - cost 1) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk280 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [16]) 9 16 ((((35 - width false 0) - width false 0) - width false 1) - width false 16) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 16) ((((10 - cost 0) - cost 0) - cost 1) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk281 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [17]) 9 17 ((((35 - width false 0) - width false 0) - width false 1) - width false 17) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 17) ((((10 - cost 0) - cost 0) - cost 1) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk282 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [18]) 9 18 ((((35 - width false 0) - width false 0) - width false 1) - width false 18) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 18) ((((10 - cost 0) - cost 0) - cost 1) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk283 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [19]) 9 19 ((((35 - width false 0) - width false 0) - width false 1) - width false 19) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 19) ((((10 - cost 0) - cost 0) - cost 1) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk284 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [20]) 9 20 ((((35 - width false 0) - width false 0) - width false 1) - width false 20) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 20) ((((10 - cost 0) - cost 0) - cost 1) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk285 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [21]) 9 21 ((((35 - width false 0) - width false 0) - width false 1) - width false 21) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 21) ((((10 - cost 0) - cost 0) - cost 1) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk286 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [1]) ++ [22]) 9 22 ((((35 - width false 0) - width false 0) - width false 1) - width false 22) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) - isAnchor 22) ((((10 - cost 0) - cost 0) - cost 1) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk248 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [1]) 10 1 (((35 - width false 0) - width false 0) - width false 1) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) (((10 - cost 0) - cost 0) - cost 1) = true :=
  checkFrom_split false ((([] ++ [0]) ++ [0]) ++ [1]) 9 1 (((35 - width false 0) - width false 0) - width false 1) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) (((10 - cost 0) - cost 0) - cost 1) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk249
      · exact chk250
      · exact chk251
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
      · exact chk281
      · exact chk282
      · exact chk283
      · exact chk284
      · exact chk285
      · exact chk286
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk289 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [2]) 8 2 (((((35 - width false 0) - width false 0) - width false 2) - width false 2) - width false 2) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 2) (((((10 - cost 0) - cost 0) - cost 2) - cost 2) - cost 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk290 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [3]) 8 3 (((((35 - width false 0) - width false 0) - width false 2) - width false 2) - width false 3) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 3) (((((10 - cost 0) - cost 0) - cost 2) - cost 2) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk291 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [4]) 8 4 (((((35 - width false 0) - width false 0) - width false 2) - width false 2) - width false 4) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 4) (((((10 - cost 0) - cost 0) - cost 2) - cost 2) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk292 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [5]) 8 5 (((((35 - width false 0) - width false 0) - width false 2) - width false 2) - width false 5) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 5) (((((10 - cost 0) - cost 0) - cost 2) - cost 2) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk293 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [6]) 8 6 (((((35 - width false 0) - width false 0) - width false 2) - width false 2) - width false 6) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 6) (((((10 - cost 0) - cost 0) - cost 2) - cost 2) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk294 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [7]) 8 7 (((((35 - width false 0) - width false 0) - width false 2) - width false 2) - width false 7) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 7) (((((10 - cost 0) - cost 0) - cost 2) - cost 2) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk295 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [8]) 8 8 (((((35 - width false 0) - width false 0) - width false 2) - width false 2) - width false 8) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 8) (((((10 - cost 0) - cost 0) - cost 2) - cost 2) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk296 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [9]) 8 9 (((((35 - width false 0) - width false 0) - width false 2) - width false 2) - width false 9) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 9) (((((10 - cost 0) - cost 0) - cost 2) - cost 2) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk297 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [10]) 8 10 (((((35 - width false 0) - width false 0) - width false 2) - width false 2) - width false 10) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 10) (((((10 - cost 0) - cost 0) - cost 2) - cost 2) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk298 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [11]) 8 11 (((((35 - width false 0) - width false 0) - width false 2) - width false 2) - width false 11) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 11) (((((10 - cost 0) - cost 0) - cost 2) - cost 2) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk299 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [12]) 8 12 (((((35 - width false 0) - width false 0) - width false 2) - width false 2) - width false 12) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 12) (((((10 - cost 0) - cost 0) - cost 2) - cost 2) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk300 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [13]) 8 13 (((((35 - width false 0) - width false 0) - width false 2) - width false 2) - width false 13) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 13) (((((10 - cost 0) - cost 0) - cost 2) - cost 2) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk301 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [14]) 8 14 (((((35 - width false 0) - width false 0) - width false 2) - width false 2) - width false 14) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 14) (((((10 - cost 0) - cost 0) - cost 2) - cost 2) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk302 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [15]) 8 15 (((((35 - width false 0) - width false 0) - width false 2) - width false 2) - width false 15) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 15) (((((10 - cost 0) - cost 0) - cost 2) - cost 2) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk303 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [16]) 8 16 (((((35 - width false 0) - width false 0) - width false 2) - width false 2) - width false 16) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 16) (((((10 - cost 0) - cost 0) - cost 2) - cost 2) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk304 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [17]) 8 17 (((((35 - width false 0) - width false 0) - width false 2) - width false 2) - width false 17) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 17) (((((10 - cost 0) - cost 0) - cost 2) - cost 2) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk305 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [18]) 8 18 (((((35 - width false 0) - width false 0) - width false 2) - width false 2) - width false 18) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 18) (((((10 - cost 0) - cost 0) - cost 2) - cost 2) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk306 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [19]) 8 19 (((((35 - width false 0) - width false 0) - width false 2) - width false 2) - width false 19) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 19) (((((10 - cost 0) - cost 0) - cost 2) - cost 2) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk307 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [20]) 8 20 (((((35 - width false 0) - width false 0) - width false 2) - width false 2) - width false 20) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 20) (((((10 - cost 0) - cost 0) - cost 2) - cost 2) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk308 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) ++ [21]) 8 21 (((((35 - width false 0) - width false 0) - width false 2) - width false 2) - width false 21) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 21) (((((10 - cost 0) - cost 0) - cost 2) - cost 2) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk288 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) 9 2 ((((35 - width false 0) - width false 0) - width false 2) - width false 2) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 2) ((((10 - cost 0) - cost 0) - cost 2) - cost 2) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [2]) 8 2 ((((35 - width false 0) - width false 0) - width false 2) - width false 2) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 2) ((((10 - cost 0) - cost 0) - cost 2) - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · exact chk300
      · exact chk301
      · exact chk302
      · exact chk303
      · exact chk304
      · exact chk305
      · exact chk306
      · exact chk307
      · exact chk308
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk310 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [3]) 8 3 (((((35 - width false 0) - width false 0) - width false 2) - width false 3) - width false 3) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 3) (((((10 - cost 0) - cost 0) - cost 2) - cost 3) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk311 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [4]) 8 4 (((((35 - width false 0) - width false 0) - width false 2) - width false 3) - width false 4) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 4) (((((10 - cost 0) - cost 0) - cost 2) - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk312 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [5]) 8 5 (((((35 - width false 0) - width false 0) - width false 2) - width false 3) - width false 5) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 5) (((((10 - cost 0) - cost 0) - cost 2) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk313 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [6]) 8 6 (((((35 - width false 0) - width false 0) - width false 2) - width false 3) - width false 6) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 6) (((((10 - cost 0) - cost 0) - cost 2) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk314 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [7]) 8 7 (((((35 - width false 0) - width false 0) - width false 2) - width false 3) - width false 7) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 7) (((((10 - cost 0) - cost 0) - cost 2) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk315 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [8]) 8 8 (((((35 - width false 0) - width false 0) - width false 2) - width false 3) - width false 8) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 8) (((((10 - cost 0) - cost 0) - cost 2) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk316 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [9]) 8 9 (((((35 - width false 0) - width false 0) - width false 2) - width false 3) - width false 9) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 9) (((((10 - cost 0) - cost 0) - cost 2) - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk317 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [10]) 8 10 (((((35 - width false 0) - width false 0) - width false 2) - width false 3) - width false 10) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 10) (((((10 - cost 0) - cost 0) - cost 2) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk318 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [11]) 8 11 (((((35 - width false 0) - width false 0) - width false 2) - width false 3) - width false 11) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 11) (((((10 - cost 0) - cost 0) - cost 2) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk319 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [12]) 8 12 (((((35 - width false 0) - width false 0) - width false 2) - width false 3) - width false 12) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 12) (((((10 - cost 0) - cost 0) - cost 2) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk320 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [13]) 8 13 (((((35 - width false 0) - width false 0) - width false 2) - width false 3) - width false 13) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 13) (((((10 - cost 0) - cost 0) - cost 2) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk321 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [14]) 8 14 (((((35 - width false 0) - width false 0) - width false 2) - width false 3) - width false 14) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 14) (((((10 - cost 0) - cost 0) - cost 2) - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk322 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [15]) 8 15 (((((35 - width false 0) - width false 0) - width false 2) - width false 3) - width false 15) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 15) (((((10 - cost 0) - cost 0) - cost 2) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk323 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [16]) 8 16 (((((35 - width false 0) - width false 0) - width false 2) - width false 3) - width false 16) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 16) (((((10 - cost 0) - cost 0) - cost 2) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk324 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [17]) 8 17 (((((35 - width false 0) - width false 0) - width false 2) - width false 3) - width false 17) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 17) (((((10 - cost 0) - cost 0) - cost 2) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk325 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [18]) 8 18 (((((35 - width false 0) - width false 0) - width false 2) - width false 3) - width false 18) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 18) (((((10 - cost 0) - cost 0) - cost 2) - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk326 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [19]) 8 19 (((((35 - width false 0) - width false 0) - width false 2) - width false 3) - width false 19) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 19) (((((10 - cost 0) - cost 0) - cost 2) - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk327 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [20]) 8 20 (((((35 - width false 0) - width false 0) - width false 2) - width false 3) - width false 20) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 20) (((((10 - cost 0) - cost 0) - cost 2) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk328 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) ++ [21]) 8 21 (((((35 - width false 0) - width false 0) - width false 2) - width false 3) - width false 21) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 21) (((((10 - cost 0) - cost 0) - cost 2) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk309 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) 9 3 ((((35 - width false 0) - width false 0) - width false 2) - width false 3) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 3) ((((10 - cost 0) - cost 0) - cost 2) - cost 3) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) 8 3 ((((35 - width false 0) - width false 0) - width false 2) - width false 3) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 3) ((((10 - cost 0) - cost 0) - cost 2) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk310
      · exact chk311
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
      · exact chk324
      · exact chk325
      · exact chk326
      · exact chk327
      · exact chk328
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk331 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [4]) ++ [4]) 7 4 ((((((35 - width false 0) - width false 0) - width false 2) - width false 4) - width false 4) - width false 4) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 4) - isAnchor 4) ((((((10 - cost 0) - cost 0) - cost 2) - cost 4) - cost 4) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk332 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [4]) ++ [5]) 7 5 ((((((35 - width false 0) - width false 0) - width false 2) - width false 4) - width false 4) - width false 5) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 4) - isAnchor 5) ((((((10 - cost 0) - cost 0) - cost 2) - cost 4) - cost 4) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk333 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [4]) ++ [6]) 7 6 ((((((35 - width false 0) - width false 0) - width false 2) - width false 4) - width false 4) - width false 6) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 4) - isAnchor 6) ((((((10 - cost 0) - cost 0) - cost 2) - cost 4) - cost 4) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk334 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [4]) ++ [7]) 7 7 ((((((35 - width false 0) - width false 0) - width false 2) - width false 4) - width false 4) - width false 7) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 4) - isAnchor 7) ((((((10 - cost 0) - cost 0) - cost 2) - cost 4) - cost 4) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk335 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [4]) ++ [8]) 7 8 ((((((35 - width false 0) - width false 0) - width false 2) - width false 4) - width false 4) - width false 8) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 4) - isAnchor 8) ((((((10 - cost 0) - cost 0) - cost 2) - cost 4) - cost 4) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk336 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [4]) ++ [9]) 7 9 ((((((35 - width false 0) - width false 0) - width false 2) - width false 4) - width false 4) - width false 9) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 4) - isAnchor 9) ((((((10 - cost 0) - cost 0) - cost 2) - cost 4) - cost 4) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk337 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [4]) ++ [10]) 7 10 ((((((35 - width false 0) - width false 0) - width false 2) - width false 4) - width false 4) - width false 10) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 4) - isAnchor 10) ((((((10 - cost 0) - cost 0) - cost 2) - cost 4) - cost 4) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk338 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [4]) ++ [11]) 7 11 ((((((35 - width false 0) - width false 0) - width false 2) - width false 4) - width false 4) - width false 11) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 4) - isAnchor 11) ((((((10 - cost 0) - cost 0) - cost 2) - cost 4) - cost 4) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk339 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [4]) ++ [12]) 7 12 ((((((35 - width false 0) - width false 0) - width false 2) - width false 4) - width false 4) - width false 12) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 4) - isAnchor 12) ((((((10 - cost 0) - cost 0) - cost 2) - cost 4) - cost 4) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk340 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [4]) ++ [13]) 7 13 ((((((35 - width false 0) - width false 0) - width false 2) - width false 4) - width false 4) - width false 13) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 4) - isAnchor 13) ((((((10 - cost 0) - cost 0) - cost 2) - cost 4) - cost 4) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk341 : checkFrom false (((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [4]) ++ [14]) 7 14 ((((((35 - width false 0) - width false 0) - width false 2) - width false 4) - width false 4) - width false 14) ((((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 4) - isAnchor 14) ((((((10 - cost 0) - cost 0) - cost 2) - cost 4) - cost 4) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk330 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [4]) 8 4 (((((35 - width false 0) - width false 0) - width false 2) - width false 4) - width false 4) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 4) (((((10 - cost 0) - cost 0) - cost 2) - cost 4) - cost 4) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [4]) 7 4 (((((35 - width false 0) - width false 0) - width false 2) - width false 4) - width false 4) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 4) (((((10 - cost 0) - cost 0) - cost 2) - cost 4) - cost 4) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk331
      · exact chk332
      · exact chk333
      · exact chk334
      · exact chk335
      · exact chk336
      · exact chk337
      · exact chk338
      · exact chk339
      · exact chk340
      · exact chk341
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk342 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [5]) 8 5 (((((35 - width false 0) - width false 0) - width false 2) - width false 4) - width false 5) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 5) (((((10 - cost 0) - cost 0) - cost 2) - cost 4) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk343 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [6]) 8 6 (((((35 - width false 0) - width false 0) - width false 2) - width false 4) - width false 6) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 6) (((((10 - cost 0) - cost 0) - cost 2) - cost 4) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk344 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [7]) 8 7 (((((35 - width false 0) - width false 0) - width false 2) - width false 4) - width false 7) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 7) (((((10 - cost 0) - cost 0) - cost 2) - cost 4) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk345 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [8]) 8 8 (((((35 - width false 0) - width false 0) - width false 2) - width false 4) - width false 8) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 8) (((((10 - cost 0) - cost 0) - cost 2) - cost 4) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk346 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [9]) 8 9 (((((35 - width false 0) - width false 0) - width false 2) - width false 4) - width false 9) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 9) (((((10 - cost 0) - cost 0) - cost 2) - cost 4) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk347 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [10]) 8 10 (((((35 - width false 0) - width false 0) - width false 2) - width false 4) - width false 10) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 10) (((((10 - cost 0) - cost 0) - cost 2) - cost 4) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk348 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [11]) 8 11 (((((35 - width false 0) - width false 0) - width false 2) - width false 4) - width false 11) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 11) (((((10 - cost 0) - cost 0) - cost 2) - cost 4) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk349 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [12]) 8 12 (((((35 - width false 0) - width false 0) - width false 2) - width false 4) - width false 12) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 12) (((((10 - cost 0) - cost 0) - cost 2) - cost 4) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk350 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [13]) 8 13 (((((35 - width false 0) - width false 0) - width false 2) - width false 4) - width false 13) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 13) (((((10 - cost 0) - cost 0) - cost 2) - cost 4) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk351 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [14]) 8 14 (((((35 - width false 0) - width false 0) - width false 2) - width false 4) - width false 14) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 14) (((((10 - cost 0) - cost 0) - cost 2) - cost 4) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk352 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [15]) 8 15 (((((35 - width false 0) - width false 0) - width false 2) - width false 4) - width false 15) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 15) (((((10 - cost 0) - cost 0) - cost 2) - cost 4) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk353 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) ++ [16]) 8 16 (((((35 - width false 0) - width false 0) - width false 2) - width false 4) - width false 16) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 16) (((((10 - cost 0) - cost 0) - cost 2) - cost 4) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk329 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) 9 4 ((((35 - width false 0) - width false 0) - width false 2) - width false 4) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) ((((10 - cost 0) - cost 0) - cost 2) - cost 4) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [4]) 8 4 ((((35 - width false 0) - width false 0) - width false 2) - width false 4) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 4) ((((10 - cost 0) - cost 0) - cost 2) - cost 4) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk330
      · exact chk342
      · exact chk343
      · exact chk344
      · exact chk345
      · exact chk346
      · exact chk347
      · exact chk348
      · exact chk349
      · exact chk350
      · exact chk351
      · exact chk352
      · exact chk353
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk354 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [5]) 9 5 ((((35 - width false 0) - width false 0) - width false 2) - width false 5) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 5) ((((10 - cost 0) - cost 0) - cost 2) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk355 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [6]) 9 6 ((((35 - width false 0) - width false 0) - width false 2) - width false 6) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 6) ((((10 - cost 0) - cost 0) - cost 2) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk356 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [7]) 9 7 ((((35 - width false 0) - width false 0) - width false 2) - width false 7) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 7) ((((10 - cost 0) - cost 0) - cost 2) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk357 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [8]) 9 8 ((((35 - width false 0) - width false 0) - width false 2) - width false 8) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 8) ((((10 - cost 0) - cost 0) - cost 2) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk359 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [9]) ++ [10]) 8 10 (((((35 - width false 0) - width false 0) - width false 2) - width false 9) - width false 10) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 9) - isAnchor 10) (((((10 - cost 0) - cost 0) - cost 2) - cost 9) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk360 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [9]) ++ [11]) 8 11 (((((35 - width false 0) - width false 0) - width false 2) - width false 9) - width false 11) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 9) - isAnchor 11) (((((10 - cost 0) - cost 0) - cost 2) - cost 9) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk361 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [9]) ++ [12]) 8 12 (((((35 - width false 0) - width false 0) - width false 2) - width false 9) - width false 12) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 9) - isAnchor 12) (((((10 - cost 0) - cost 0) - cost 2) - cost 9) - cost 12) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [9]) ++ [12]) 7 12 (((((35 - width false 0) - width false 0) - width false 2) - width false 9) - width false 12) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 9) - isAnchor 12) (((((10 - cost 0) - cost 0) - cost 2) - cost 9) - cost 12) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk362 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [9]) ++ [15]) 8 15 (((((35 - width false 0) - width false 0) - width false 2) - width false 9) - width false 15) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 9) - isAnchor 15) (((((10 - cost 0) - cost 0) - cost 2) - cost 9) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk363 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [2]) ++ [9]) ++ [16]) 8 16 (((((35 - width false 0) - width false 0) - width false 2) - width false 9) - width false 16) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 9) - isAnchor 16) (((((10 - cost 0) - cost 0) - cost 2) - cost 9) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk358 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [9]) 9 9 ((((35 - width false 0) - width false 0) - width false 2) - width false 9) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 9) ((((10 - cost 0) - cost 0) - cost 2) - cost 9) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [9]) 8 9 ((((35 - width false 0) - width false 0) - width false 2) - width false 9) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 9) ((((10 - cost 0) - cost 0) - cost 2) - cost 9) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk359
      · exact chk360
      · exact chk361
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk362
      · exact chk363
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk364 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [10]) 9 10 ((((35 - width false 0) - width false 0) - width false 2) - width false 10) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 10) ((((10 - cost 0) - cost 0) - cost 2) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk365 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [11]) 9 11 ((((35 - width false 0) - width false 0) - width false 2) - width false 11) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 11) ((((10 - cost 0) - cost 0) - cost 2) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk366 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [12]) 9 12 ((((35 - width false 0) - width false 0) - width false 2) - width false 12) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 12) ((((10 - cost 0) - cost 0) - cost 2) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk367 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [13]) 9 13 ((((35 - width false 0) - width false 0) - width false 2) - width false 13) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 13) ((((10 - cost 0) - cost 0) - cost 2) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk368 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [14]) 9 14 ((((35 - width false 0) - width false 0) - width false 2) - width false 14) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 14) ((((10 - cost 0) - cost 0) - cost 2) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk369 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [15]) 9 15 ((((35 - width false 0) - width false 0) - width false 2) - width false 15) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 15) ((((10 - cost 0) - cost 0) - cost 2) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk370 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [16]) 9 16 ((((35 - width false 0) - width false 0) - width false 2) - width false 16) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 16) ((((10 - cost 0) - cost 0) - cost 2) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk371 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [17]) 9 17 ((((35 - width false 0) - width false 0) - width false 2) - width false 17) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 17) ((((10 - cost 0) - cost 0) - cost 2) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk372 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [18]) 9 18 ((((35 - width false 0) - width false 0) - width false 2) - width false 18) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 18) ((((10 - cost 0) - cost 0) - cost 2) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk373 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [19]) 9 19 ((((35 - width false 0) - width false 0) - width false 2) - width false 19) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 19) ((((10 - cost 0) - cost 0) - cost 2) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk374 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [20]) 9 20 ((((35 - width false 0) - width false 0) - width false 2) - width false 20) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 20) ((((10 - cost 0) - cost 0) - cost 2) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk375 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [21]) 9 21 ((((35 - width false 0) - width false 0) - width false 2) - width false 21) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 21) ((((10 - cost 0) - cost 0) - cost 2) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk376 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [2]) ++ [22]) 9 22 ((((35 - width false 0) - width false 0) - width false 2) - width false 22) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 22) ((((10 - cost 0) - cost 0) - cost 2) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk287 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [2]) 10 2 (((35 - width false 0) - width false 0) - width false 2) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) (((10 - cost 0) - cost 0) - cost 2) = true :=
  checkFrom_split false ((([] ++ [0]) ++ [0]) ++ [2]) 9 2 (((35 - width false 0) - width false 0) - width false 2) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) (((10 - cost 0) - cost 0) - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk288
      · exact chk309
      · exact chk329
      · exact chk354
      · exact chk355
      · exact chk356
      · exact chk357
      · exact chk358
      · exact chk364
      · exact chk365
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
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk379 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [3]) 8 3 (((((35 - width false 0) - width false 0) - width false 3) - width false 3) - width false 3) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 3) (((((10 - cost 0) - cost 0) - cost 3) - cost 3) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk380 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [4]) 8 4 (((((35 - width false 0) - width false 0) - width false 3) - width false 3) - width false 4) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 4) (((((10 - cost 0) - cost 0) - cost 3) - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk381 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [5]) 8 5 (((((35 - width false 0) - width false 0) - width false 3) - width false 3) - width false 5) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 5) (((((10 - cost 0) - cost 0) - cost 3) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk382 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [6]) 8 6 (((((35 - width false 0) - width false 0) - width false 3) - width false 3) - width false 6) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 6) (((((10 - cost 0) - cost 0) - cost 3) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk383 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [7]) 8 7 (((((35 - width false 0) - width false 0) - width false 3) - width false 3) - width false 7) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 7) (((((10 - cost 0) - cost 0) - cost 3) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk384 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [8]) 8 8 (((((35 - width false 0) - width false 0) - width false 3) - width false 3) - width false 8) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 8) (((((10 - cost 0) - cost 0) - cost 3) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk385 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [9]) 8 9 (((((35 - width false 0) - width false 0) - width false 3) - width false 3) - width false 9) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 9) (((((10 - cost 0) - cost 0) - cost 3) - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk386 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [10]) 8 10 (((((35 - width false 0) - width false 0) - width false 3) - width false 3) - width false 10) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 10) (((((10 - cost 0) - cost 0) - cost 3) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk387 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [11]) 8 11 (((((35 - width false 0) - width false 0) - width false 3) - width false 3) - width false 11) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 11) (((((10 - cost 0) - cost 0) - cost 3) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk388 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [12]) 8 12 (((((35 - width false 0) - width false 0) - width false 3) - width false 3) - width false 12) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 12) (((((10 - cost 0) - cost 0) - cost 3) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk389 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [13]) 8 13 (((((35 - width false 0) - width false 0) - width false 3) - width false 3) - width false 13) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 13) (((((10 - cost 0) - cost 0) - cost 3) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk390 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [14]) 8 14 (((((35 - width false 0) - width false 0) - width false 3) - width false 3) - width false 14) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 14) (((((10 - cost 0) - cost 0) - cost 3) - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk391 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [15]) 8 15 (((((35 - width false 0) - width false 0) - width false 3) - width false 3) - width false 15) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 15) (((((10 - cost 0) - cost 0) - cost 3) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk392 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [16]) 8 16 (((((35 - width false 0) - width false 0) - width false 3) - width false 3) - width false 16) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 16) (((((10 - cost 0) - cost 0) - cost 3) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk393 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [17]) 8 17 (((((35 - width false 0) - width false 0) - width false 3) - width false 3) - width false 17) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 17) (((((10 - cost 0) - cost 0) - cost 3) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk394 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [18]) 8 18 (((((35 - width false 0) - width false 0) - width false 3) - width false 3) - width false 18) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 18) (((((10 - cost 0) - cost 0) - cost 3) - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk395 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [19]) 8 19 (((((35 - width false 0) - width false 0) - width false 3) - width false 3) - width false 19) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 19) (((((10 - cost 0) - cost 0) - cost 3) - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk396 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [20]) 8 20 (((((35 - width false 0) - width false 0) - width false 3) - width false 3) - width false 20) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 20) (((((10 - cost 0) - cost 0) - cost 3) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk397 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) ++ [21]) 8 21 (((((35 - width false 0) - width false 0) - width false 3) - width false 3) - width false 21) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 21) (((((10 - cost 0) - cost 0) - cost 3) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk378 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) 9 3 ((((35 - width false 0) - width false 0) - width false 3) - width false 3) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 3) ((((10 - cost 0) - cost 0) - cost 3) - cost 3) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [3]) 8 3 ((((35 - width false 0) - width false 0) - width false 3) - width false 3) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 3) ((((10 - cost 0) - cost 0) - cost 3) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk379
      · exact chk380
      · exact chk381
      · exact chk382
      · exact chk383
      · exact chk384
      · exact chk385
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
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk398 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [4]) 9 4 ((((35 - width false 0) - width false 0) - width false 3) - width false 4) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 4) ((((10 - cost 0) - cost 0) - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk399 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [5]) 9 5 ((((35 - width false 0) - width false 0) - width false 3) - width false 5) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 5) ((((10 - cost 0) - cost 0) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk400 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [6]) 9 6 ((((35 - width false 0) - width false 0) - width false 3) - width false 6) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 6) ((((10 - cost 0) - cost 0) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk401 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [7]) 9 7 ((((35 - width false 0) - width false 0) - width false 3) - width false 7) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 7) ((((10 - cost 0) - cost 0) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk402 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [8]) 9 8 ((((35 - width false 0) - width false 0) - width false 3) - width false 8) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 8) ((((10 - cost 0) - cost 0) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk403 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [9]) 9 9 ((((35 - width false 0) - width false 0) - width false 3) - width false 9) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 9) ((((10 - cost 0) - cost 0) - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk404 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [10]) 9 10 ((((35 - width false 0) - width false 0) - width false 3) - width false 10) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 10) ((((10 - cost 0) - cost 0) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk405 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [11]) 9 11 ((((35 - width false 0) - width false 0) - width false 3) - width false 11) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 11) ((((10 - cost 0) - cost 0) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk406 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [12]) 9 12 ((((35 - width false 0) - width false 0) - width false 3) - width false 12) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 12) ((((10 - cost 0) - cost 0) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk407 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [13]) 9 13 ((((35 - width false 0) - width false 0) - width false 3) - width false 13) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 13) ((((10 - cost 0) - cost 0) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk408 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [14]) 9 14 ((((35 - width false 0) - width false 0) - width false 3) - width false 14) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 14) ((((10 - cost 0) - cost 0) - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk409 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [15]) 9 15 ((((35 - width false 0) - width false 0) - width false 3) - width false 15) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 15) ((((10 - cost 0) - cost 0) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk410 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [16]) 9 16 ((((35 - width false 0) - width false 0) - width false 3) - width false 16) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 16) ((((10 - cost 0) - cost 0) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk411 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [17]) 9 17 ((((35 - width false 0) - width false 0) - width false 3) - width false 17) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 17) ((((10 - cost 0) - cost 0) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk412 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [18]) 9 18 ((((35 - width false 0) - width false 0) - width false 3) - width false 18) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 18) ((((10 - cost 0) - cost 0) - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk413 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [19]) 9 19 ((((35 - width false 0) - width false 0) - width false 3) - width false 19) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 19) ((((10 - cost 0) - cost 0) - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk414 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [20]) 9 20 ((((35 - width false 0) - width false 0) - width false 3) - width false 20) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 20) ((((10 - cost 0) - cost 0) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk415 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [21]) 9 21 ((((35 - width false 0) - width false 0) - width false 3) - width false 21) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 21) ((((10 - cost 0) - cost 0) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk416 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [3]) ++ [22]) 9 22 ((((35 - width false 0) - width false 0) - width false 3) - width false 22) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) - isAnchor 22) ((((10 - cost 0) - cost 0) - cost 3) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk377 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [3]) 10 3 (((35 - width false 0) - width false 0) - width false 3) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) (((10 - cost 0) - cost 0) - cost 3) = true :=
  checkFrom_split false ((([] ++ [0]) ++ [0]) ++ [3]) 9 3 (((35 - width false 0) - width false 0) - width false 3) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) (((10 - cost 0) - cost 0) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk378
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
      · exact chk411
      · exact chk412
      · exact chk413
      · exact chk414
      · exact chk415
      · exact chk416
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk419 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [4]) ++ [4]) ++ [4]) 8 4 (((((35 - width false 0) - width false 0) - width false 4) - width false 4) - width false 4) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 4) (((((10 - cost 0) - cost 0) - cost 4) - cost 4) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk420 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [4]) ++ [4]) ++ [5]) 8 5 (((((35 - width false 0) - width false 0) - width false 4) - width false 4) - width false 5) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 5) (((((10 - cost 0) - cost 0) - cost 4) - cost 4) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk421 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [4]) ++ [4]) ++ [6]) 8 6 (((((35 - width false 0) - width false 0) - width false 4) - width false 4) - width false 6) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 6) (((((10 - cost 0) - cost 0) - cost 4) - cost 4) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk422 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [4]) ++ [4]) ++ [7]) 8 7 (((((35 - width false 0) - width false 0) - width false 4) - width false 4) - width false 7) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 7) (((((10 - cost 0) - cost 0) - cost 4) - cost 4) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk423 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [4]) ++ [4]) ++ [8]) 8 8 (((((35 - width false 0) - width false 0) - width false 4) - width false 4) - width false 8) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 8) (((((10 - cost 0) - cost 0) - cost 4) - cost 4) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk424 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [4]) ++ [4]) ++ [9]) 8 9 (((((35 - width false 0) - width false 0) - width false 4) - width false 4) - width false 9) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 9) (((((10 - cost 0) - cost 0) - cost 4) - cost 4) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk425 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [4]) ++ [4]) ++ [10]) 8 10 (((((35 - width false 0) - width false 0) - width false 4) - width false 4) - width false 10) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 10) (((((10 - cost 0) - cost 0) - cost 4) - cost 4) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk426 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [4]) ++ [4]) ++ [11]) 8 11 (((((35 - width false 0) - width false 0) - width false 4) - width false 4) - width false 11) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 11) (((((10 - cost 0) - cost 0) - cost 4) - cost 4) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk427 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [4]) ++ [4]) ++ [12]) 8 12 (((((35 - width false 0) - width false 0) - width false 4) - width false 4) - width false 12) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 12) (((((10 - cost 0) - cost 0) - cost 4) - cost 4) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk428 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [4]) ++ [4]) ++ [13]) 8 13 (((((35 - width false 0) - width false 0) - width false 4) - width false 4) - width false 13) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 13) (((((10 - cost 0) - cost 0) - cost 4) - cost 4) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk429 : checkFrom false ((((([] ++ [0]) ++ [0]) ++ [4]) ++ [4]) ++ [14]) 8 14 (((((35 - width false 0) - width false 0) - width false 4) - width false 4) - width false 14) (((((7 - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 14) (((((10 - cost 0) - cost 0) - cost 4) - cost 4) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk418 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [4]) ++ [4]) 9 4 ((((35 - width false 0) - width false 0) - width false 4) - width false 4) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 4) ((((10 - cost 0) - cost 0) - cost 4) - cost 4) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [0]) ++ [4]) ++ [4]) 8 4 ((((35 - width false 0) - width false 0) - width false 4) - width false 4) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 4) ((((10 - cost 0) - cost 0) - cost 4) - cost 4) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk419
      · exact chk420
      · exact chk421
      · exact chk422
      · exact chk423
      · exact chk424
      · exact chk425
      · exact chk426
      · exact chk427
      · exact chk428
      · exact chk429
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk430 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [4]) ++ [5]) 9 5 ((((35 - width false 0) - width false 0) - width false 4) - width false 5) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 5) ((((10 - cost 0) - cost 0) - cost 4) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk431 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [4]) ++ [6]) 9 6 ((((35 - width false 0) - width false 0) - width false 4) - width false 6) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 6) ((((10 - cost 0) - cost 0) - cost 4) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk432 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [4]) ++ [7]) 9 7 ((((35 - width false 0) - width false 0) - width false 4) - width false 7) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 7) ((((10 - cost 0) - cost 0) - cost 4) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk433 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [4]) ++ [8]) 9 8 ((((35 - width false 0) - width false 0) - width false 4) - width false 8) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 8) ((((10 - cost 0) - cost 0) - cost 4) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk434 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [4]) ++ [9]) 9 9 ((((35 - width false 0) - width false 0) - width false 4) - width false 9) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 9) ((((10 - cost 0) - cost 0) - cost 4) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk435 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [4]) ++ [10]) 9 10 ((((35 - width false 0) - width false 0) - width false 4) - width false 10) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 10) ((((10 - cost 0) - cost 0) - cost 4) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk436 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [4]) ++ [11]) 9 11 ((((35 - width false 0) - width false 0) - width false 4) - width false 11) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 11) ((((10 - cost 0) - cost 0) - cost 4) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk437 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [4]) ++ [12]) 9 12 ((((35 - width false 0) - width false 0) - width false 4) - width false 12) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 12) ((((10 - cost 0) - cost 0) - cost 4) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk438 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [4]) ++ [13]) 9 13 ((((35 - width false 0) - width false 0) - width false 4) - width false 13) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 13) ((((10 - cost 0) - cost 0) - cost 4) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk439 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [4]) ++ [14]) 9 14 ((((35 - width false 0) - width false 0) - width false 4) - width false 14) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 14) ((((10 - cost 0) - cost 0) - cost 4) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk440 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [4]) ++ [15]) 9 15 ((((35 - width false 0) - width false 0) - width false 4) - width false 15) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 15) ((((10 - cost 0) - cost 0) - cost 4) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk441 : checkFrom false (((([] ++ [0]) ++ [0]) ++ [4]) ++ [16]) 9 16 ((((35 - width false 0) - width false 0) - width false 4) - width false 16) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 4) - isAnchor 16) ((((10 - cost 0) - cost 0) - cost 4) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk417 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [4]) 10 4 (((35 - width false 0) - width false 0) - width false 4) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 4) (((10 - cost 0) - cost 0) - cost 4) = true :=
  checkFrom_split false ((([] ++ [0]) ++ [0]) ++ [4]) 9 4 (((35 - width false 0) - width false 0) - width false 4) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 4) (((10 - cost 0) - cost 0) - cost 4) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk418
      · exact chk430
      · exact chk431
      · exact chk432
      · exact chk433
      · exact chk434
      · exact chk435
      · exact chk436
      · exact chk437
      · exact chk438
      · exact chk439
      · exact chk440
      · exact chk441
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk442 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [5]) 10 5 (((35 - width false 0) - width false 0) - width false 5) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 5) (((10 - cost 0) - cost 0) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk443 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [6]) 10 6 (((35 - width false 0) - width false 0) - width false 6) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 6) (((10 - cost 0) - cost 0) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk444 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [7]) 10 7 (((35 - width false 0) - width false 0) - width false 7) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 7) (((10 - cost 0) - cost 0) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk445 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [8]) 10 8 (((35 - width false 0) - width false 0) - width false 8) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 8) (((10 - cost 0) - cost 0) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk446 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [9]) 10 9 (((35 - width false 0) - width false 0) - width false 9) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 9) (((10 - cost 0) - cost 0) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk447 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [10]) 10 10 (((35 - width false 0) - width false 0) - width false 10) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 10) (((10 - cost 0) - cost 0) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk448 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [11]) 10 11 (((35 - width false 0) - width false 0) - width false 11) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 11) (((10 - cost 0) - cost 0) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk449 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [12]) 10 12 (((35 - width false 0) - width false 0) - width false 12) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 12) (((10 - cost 0) - cost 0) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk450 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [13]) 10 13 (((35 - width false 0) - width false 0) - width false 13) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 13) (((10 - cost 0) - cost 0) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk451 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [14]) 10 14 (((35 - width false 0) - width false 0) - width false 14) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 14) (((10 - cost 0) - cost 0) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk452 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [15]) 10 15 (((35 - width false 0) - width false 0) - width false 15) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 15) (((10 - cost 0) - cost 0) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk453 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [16]) 10 16 (((35 - width false 0) - width false 0) - width false 16) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 16) (((10 - cost 0) - cost 0) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk454 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [17]) 10 17 (((35 - width false 0) - width false 0) - width false 17) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 17) (((10 - cost 0) - cost 0) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk455 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [18]) 10 18 (((35 - width false 0) - width false 0) - width false 18) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 18) (((10 - cost 0) - cost 0) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk456 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [19]) 10 19 (((35 - width false 0) - width false 0) - width false 19) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 19) (((10 - cost 0) - cost 0) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk457 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [20]) 10 20 (((35 - width false 0) - width false 0) - width false 20) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 20) (((10 - cost 0) - cost 0) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk458 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [21]) 10 21 (((35 - width false 0) - width false 0) - width false 21) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 21) (((10 - cost 0) - cost 0) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk459 : checkFrom false ((([] ++ [0]) ++ [0]) ++ [22]) 10 22 (((35 - width false 0) - width false 0) - width false 22) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 22) (((10 - cost 0) - cost 0) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk3 : checkFrom false (([] ++ [0]) ++ [0]) 11 0 ((35 - width false 0) - width false 0) ((7 - isAnchor 0) - isAnchor 0) ((10 - cost 0) - cost 0) = true :=
  checkFrom_split false (([] ++ [0]) ++ [0]) 10 0 ((35 - width false 0) - width false 0) ((7 - isAnchor 0) - isAnchor 0) ((10 - cost 0) - cost 0) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk4
      · exact chk248
      · exact chk287
      · exact chk377
      · exact chk417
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
      · exact chk454
      · exact chk455
      · exact chk456
      · exact chk457
      · exact chk458
      · exact chk459
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk462 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [1]) ++ [2]) 9 2 ((((35 - width false 0) - width false 1) - width false 1) - width false 2) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 2) ((((10 - cost 0) - cost 1) - cost 1) - cost 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk463 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [1]) ++ [3]) 9 3 ((((35 - width false 0) - width false 1) - width false 1) - width false 3) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 3) ((((10 - cost 0) - cost 1) - cost 1) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk464 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [1]) ++ [4]) 9 4 ((((35 - width false 0) - width false 1) - width false 1) - width false 4) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 4) ((((10 - cost 0) - cost 1) - cost 1) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk465 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [1]) ++ [5]) 9 5 ((((35 - width false 0) - width false 1) - width false 1) - width false 5) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 5) ((((10 - cost 0) - cost 1) - cost 1) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk466 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [1]) ++ [6]) 9 6 ((((35 - width false 0) - width false 1) - width false 1) - width false 6) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 6) ((((10 - cost 0) - cost 1) - cost 1) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk467 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [1]) ++ [8]) 9 8 ((((35 - width false 0) - width false 1) - width false 1) - width false 8) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 8) ((((10 - cost 0) - cost 1) - cost 1) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk468 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [1]) ++ [10]) 9 10 ((((35 - width false 0) - width false 1) - width false 1) - width false 10) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 10) ((((10 - cost 0) - cost 1) - cost 1) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk469 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [1]) ++ [11]) 9 11 ((((35 - width false 0) - width false 1) - width false 1) - width false 11) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 11) ((((10 - cost 0) - cost 1) - cost 1) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk470 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [1]) ++ [12]) 9 12 ((((35 - width false 0) - width false 1) - width false 1) - width false 12) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 12) ((((10 - cost 0) - cost 1) - cost 1) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk471 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [1]) ++ [13]) 9 13 ((((35 - width false 0) - width false 1) - width false 1) - width false 13) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 13) ((((10 - cost 0) - cost 1) - cost 1) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk472 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [1]) ++ [15]) 9 15 ((((35 - width false 0) - width false 1) - width false 1) - width false 15) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 15) ((((10 - cost 0) - cost 1) - cost 1) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk473 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [1]) ++ [16]) 9 16 ((((35 - width false 0) - width false 1) - width false 1) - width false 16) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 16) ((((10 - cost 0) - cost 1) - cost 1) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk474 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [1]) ++ [17]) 9 17 ((((35 - width false 0) - width false 1) - width false 1) - width false 17) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 17) ((((10 - cost 0) - cost 1) - cost 1) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk475 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [1]) ++ [19]) 9 19 ((((35 - width false 0) - width false 1) - width false 1) - width false 19) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 19) ((((10 - cost 0) - cost 1) - cost 1) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk476 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [1]) ++ [20]) 9 20 ((((35 - width false 0) - width false 1) - width false 1) - width false 20) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 20) ((((10 - cost 0) - cost 1) - cost 1) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk477 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [1]) ++ [21]) 9 21 ((((35 - width false 0) - width false 1) - width false 1) - width false 21) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 21) ((((10 - cost 0) - cost 1) - cost 1) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk461 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [1]) 10 1 (((35 - width false 0) - width false 1) - width false 1) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) (((10 - cost 0) - cost 1) - cost 1) = true :=
  checkFrom_split false ((([] ++ [0]) ++ [1]) ++ [1]) 9 1 (((35 - width false 0) - width false 1) - width false 1) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) (((10 - cost 0) - cost 1) - cost 1) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk462
      · exact chk463
      · exact chk464
      · exact chk465
      · exact chk466
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk467
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk468
      · exact chk469
      · exact chk470
      · exact chk471
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk472
      · exact chk473
      · exact chk474
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk475
      · exact chk476
      · exact chk477
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk478 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [2]) 10 2 (((35 - width false 0) - width false 1) - width false 2) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) (((10 - cost 0) - cost 1) - cost 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk481 : checkFrom false ((((([] ++ [0]) ++ [1]) ++ [3]) ++ [3]) ++ [4]) 8 4 (((((35 - width false 0) - width false 1) - width false 3) - width false 3) - width false 4) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 4) (((((10 - cost 0) - cost 1) - cost 3) - cost 3) - cost 4) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [1]) ++ [3]) ++ [3]) ++ [4]) 7 4 (((((35 - width false 0) - width false 1) - width false 3) - width false 3) - width false 4) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 4) (((((10 - cost 0) - cost 1) - cost 3) - cost 3) - cost 4) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk482 : checkFrom false ((((([] ++ [0]) ++ [1]) ++ [3]) ++ [3]) ++ [5]) 8 5 (((((35 - width false 0) - width false 1) - width false 3) - width false 3) - width false 5) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 5) (((((10 - cost 0) - cost 1) - cost 3) - cost 3) - cost 5) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [1]) ++ [3]) ++ [3]) ++ [5]) 7 5 (((((35 - width false 0) - width false 1) - width false 3) - width false 3) - width false 5) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 5) (((((10 - cost 0) - cost 1) - cost 3) - cost 3) - cost 5) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk483 : checkFrom false ((((([] ++ [0]) ++ [1]) ++ [3]) ++ [3]) ++ [8]) 8 8 (((((35 - width false 0) - width false 1) - width false 3) - width false 3) - width false 8) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 8) (((((10 - cost 0) - cost 1) - cost 3) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk484 : checkFrom false ((((([] ++ [0]) ++ [1]) ++ [3]) ++ [3]) ++ [10]) 8 10 (((((35 - width false 0) - width false 1) - width false 3) - width false 3) - width false 10) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 10) (((((10 - cost 0) - cost 1) - cost 3) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk485 : checkFrom false ((((([] ++ [0]) ++ [1]) ++ [3]) ++ [3]) ++ [11]) 8 11 (((((35 - width false 0) - width false 1) - width false 3) - width false 3) - width false 11) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 11) (((((10 - cost 0) - cost 1) - cost 3) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk486 : checkFrom false ((((([] ++ [0]) ++ [1]) ++ [3]) ++ [3]) ++ [12]) 8 12 (((((35 - width false 0) - width false 1) - width false 3) - width false 3) - width false 12) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 12) (((((10 - cost 0) - cost 1) - cost 3) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk487 : checkFrom false ((((([] ++ [0]) ++ [1]) ++ [3]) ++ [3]) ++ [15]) 8 15 (((((35 - width false 0) - width false 1) - width false 3) - width false 3) - width false 15) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 15) (((((10 - cost 0) - cost 1) - cost 3) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk488 : checkFrom false ((((([] ++ [0]) ++ [1]) ++ [3]) ++ [3]) ++ [17]) 8 17 (((((35 - width false 0) - width false 1) - width false 3) - width false 3) - width false 17) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 17) (((((10 - cost 0) - cost 1) - cost 3) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk489 : checkFrom false ((((([] ++ [0]) ++ [1]) ++ [3]) ++ [3]) ++ [19]) 8 19 (((((35 - width false 0) - width false 1) - width false 3) - width false 3) - width false 19) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 19) (((((10 - cost 0) - cost 1) - cost 3) - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk490 : checkFrom false ((((([] ++ [0]) ++ [1]) ++ [3]) ++ [3]) ++ [20]) 8 20 (((((35 - width false 0) - width false 1) - width false 3) - width false 3) - width false 20) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 20) (((((10 - cost 0) - cost 1) - cost 3) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk480 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [3]) 9 3 ((((35 - width false 0) - width false 1) - width false 3) - width false 3) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 3) ((((10 - cost 0) - cost 1) - cost 3) - cost 3) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [3]) 8 3 ((((35 - width false 0) - width false 1) - width false 3) - width false 3) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 3) ((((10 - cost 0) - cost 1) - cost 3) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk481
      · exact chk482
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk483
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk484
      · exact chk485
      · exact chk486
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk487
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk488
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk489
      · exact chk490
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk491 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [4]) 9 4 ((((35 - width false 0) - width false 1) - width false 3) - width false 4) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 4) ((((10 - cost 0) - cost 1) - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk492 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [5]) 9 5 ((((35 - width false 0) - width false 1) - width false 3) - width false 5) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 5) ((((10 - cost 0) - cost 1) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk493 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [6]) 9 6 ((((35 - width false 0) - width false 1) - width false 3) - width false 6) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 6) ((((10 - cost 0) - cost 1) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk494 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [7]) 9 7 ((((35 - width false 0) - width false 1) - width false 3) - width false 7) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 7) ((((10 - cost 0) - cost 1) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk495 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [8]) 9 8 ((((35 - width false 0) - width false 1) - width false 3) - width false 8) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 8) ((((10 - cost 0) - cost 1) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk496 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [9]) 9 9 ((((35 - width false 0) - width false 1) - width false 3) - width false 9) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 9) ((((10 - cost 0) - cost 1) - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk497 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [10]) 9 10 ((((35 - width false 0) - width false 1) - width false 3) - width false 10) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 10) ((((10 - cost 0) - cost 1) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk498 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [11]) 9 11 ((((35 - width false 0) - width false 1) - width false 3) - width false 11) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 11) ((((10 - cost 0) - cost 1) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk499 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [12]) 9 12 ((((35 - width false 0) - width false 1) - width false 3) - width false 12) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 12) ((((10 - cost 0) - cost 1) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk500 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [13]) 9 13 ((((35 - width false 0) - width false 1) - width false 3) - width false 13) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 13) ((((10 - cost 0) - cost 1) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk501 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [14]) 9 14 ((((35 - width false 0) - width false 1) - width false 3) - width false 14) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 14) ((((10 - cost 0) - cost 1) - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk502 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [15]) 9 15 ((((35 - width false 0) - width false 1) - width false 3) - width false 15) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 15) ((((10 - cost 0) - cost 1) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk503 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [16]) 9 16 ((((35 - width false 0) - width false 1) - width false 3) - width false 16) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 16) ((((10 - cost 0) - cost 1) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk504 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [17]) 9 17 ((((35 - width false 0) - width false 1) - width false 3) - width false 17) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 17) ((((10 - cost 0) - cost 1) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk505 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [18]) 9 18 ((((35 - width false 0) - width false 1) - width false 3) - width false 18) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 18) ((((10 - cost 0) - cost 1) - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk506 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [19]) 9 19 ((((35 - width false 0) - width false 1) - width false 3) - width false 19) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 19) ((((10 - cost 0) - cost 1) - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk507 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [20]) 9 20 ((((35 - width false 0) - width false 1) - width false 3) - width false 20) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 20) ((((10 - cost 0) - cost 1) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk508 : checkFrom false (((([] ++ [0]) ++ [1]) ++ [3]) ++ [21]) 9 21 ((((35 - width false 0) - width false 1) - width false 3) - width false 21) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) - isAnchor 21) ((((10 - cost 0) - cost 1) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk479 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [3]) 10 3 (((35 - width false 0) - width false 1) - width false 3) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) (((10 - cost 0) - cost 1) - cost 3) = true :=
  checkFrom_split false ((([] ++ [0]) ++ [1]) ++ [3]) 9 3 (((35 - width false 0) - width false 1) - width false 3) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) (((10 - cost 0) - cost 1) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk480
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
      · exact chk501
      · exact chk502
      · exact chk503
      · exact chk504
      · exact chk505
      · exact chk506
      · exact chk507
      · exact chk508
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk509 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [4]) 10 4 (((35 - width false 0) - width false 1) - width false 4) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 4) (((10 - cost 0) - cost 1) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk510 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [5]) 10 5 (((35 - width false 0) - width false 1) - width false 5) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 5) (((10 - cost 0) - cost 1) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk511 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [6]) 10 6 (((35 - width false 0) - width false 1) - width false 6) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 6) (((10 - cost 0) - cost 1) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk512 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [7]) 10 7 (((35 - width false 0) - width false 1) - width false 7) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 7) (((10 - cost 0) - cost 1) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk513 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [8]) 10 8 (((35 - width false 0) - width false 1) - width false 8) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 8) (((10 - cost 0) - cost 1) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk514 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [9]) 10 9 (((35 - width false 0) - width false 1) - width false 9) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 9) (((10 - cost 0) - cost 1) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk515 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [10]) 10 10 (((35 - width false 0) - width false 1) - width false 10) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 10) (((10 - cost 0) - cost 1) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk516 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [11]) 10 11 (((35 - width false 0) - width false 1) - width false 11) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 11) (((10 - cost 0) - cost 1) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk517 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [12]) 10 12 (((35 - width false 0) - width false 1) - width false 12) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 12) (((10 - cost 0) - cost 1) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk518 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [13]) 10 13 (((35 - width false 0) - width false 1) - width false 13) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 13) (((10 - cost 0) - cost 1) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk519 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [14]) 10 14 (((35 - width false 0) - width false 1) - width false 14) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 14) (((10 - cost 0) - cost 1) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk520 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [15]) 10 15 (((35 - width false 0) - width false 1) - width false 15) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 15) (((10 - cost 0) - cost 1) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk521 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [16]) 10 16 (((35 - width false 0) - width false 1) - width false 16) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 16) (((10 - cost 0) - cost 1) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk522 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [17]) 10 17 (((35 - width false 0) - width false 1) - width false 17) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 17) (((10 - cost 0) - cost 1) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk523 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [18]) 10 18 (((35 - width false 0) - width false 1) - width false 18) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 18) (((10 - cost 0) - cost 1) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk524 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [19]) 10 19 (((35 - width false 0) - width false 1) - width false 19) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 19) (((10 - cost 0) - cost 1) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk525 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [20]) 10 20 (((35 - width false 0) - width false 1) - width false 20) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 20) (((10 - cost 0) - cost 1) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk526 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [21]) 10 21 (((35 - width false 0) - width false 1) - width false 21) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 21) (((10 - cost 0) - cost 1) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk527 : checkFrom false ((([] ++ [0]) ++ [1]) ++ [22]) 10 22 (((35 - width false 0) - width false 1) - width false 22) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 22) (((10 - cost 0) - cost 1) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk460 : checkFrom false (([] ++ [0]) ++ [1]) 11 1 ((35 - width false 0) - width false 1) ((7 - isAnchor 0) - isAnchor 1) ((10 - cost 0) - cost 1) = true :=
  checkFrom_split false (([] ++ [0]) ++ [1]) 10 1 ((35 - width false 0) - width false 1) ((7 - isAnchor 0) - isAnchor 1) ((10 - cost 0) - cost 1) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk461
      · exact chk478
      · exact chk479
      · exact chk509
      · exact chk510
      · exact chk511
      · exact chk512
      · exact chk513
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
      · exact chk527
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk530 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [2]) 9 2 ((((35 - width false 0) - width false 2) - width false 2) - width false 2) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 2) ((((10 - cost 0) - cost 2) - cost 2) - cost 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk531 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [3]) 9 3 ((((35 - width false 0) - width false 2) - width false 2) - width false 3) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 3) ((((10 - cost 0) - cost 2) - cost 2) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk532 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [4]) 9 4 ((((35 - width false 0) - width false 2) - width false 2) - width false 4) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 4) ((((10 - cost 0) - cost 2) - cost 2) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk533 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [5]) 9 5 ((((35 - width false 0) - width false 2) - width false 2) - width false 5) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 5) ((((10 - cost 0) - cost 2) - cost 2) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk534 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [6]) 9 6 ((((35 - width false 0) - width false 2) - width false 2) - width false 6) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 6) ((((10 - cost 0) - cost 2) - cost 2) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk535 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [7]) 9 7 ((((35 - width false 0) - width false 2) - width false 2) - width false 7) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 7) ((((10 - cost 0) - cost 2) - cost 2) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk536 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [8]) 9 8 ((((35 - width false 0) - width false 2) - width false 2) - width false 8) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 8) ((((10 - cost 0) - cost 2) - cost 2) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk538 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [9]) ++ [10]) 8 10 (((((35 - width false 0) - width false 2) - width false 2) - width false 9) - width false 10) (((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 9) - isAnchor 10) (((((10 - cost 0) - cost 2) - cost 2) - cost 9) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk539 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [9]) ++ [11]) 8 11 (((((35 - width false 0) - width false 2) - width false 2) - width false 9) - width false 11) (((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 9) - isAnchor 11) (((((10 - cost 0) - cost 2) - cost 2) - cost 9) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk540 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [9]) ++ [12]) 8 12 (((((35 - width false 0) - width false 2) - width false 2) - width false 9) - width false 12) (((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 9) - isAnchor 12) (((((10 - cost 0) - cost 2) - cost 2) - cost 9) - cost 12) = true :=
  checkFrom_split false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [9]) ++ [12]) 7 12 (((((35 - width false 0) - width false 2) - width false 2) - width false 9) - width false 12) (((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 9) - isAnchor 12) (((((10 - cost 0) - cost 2) - cost 2) - cost 9) - cost 12) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk541 : checkFrom false ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [9]) ++ [15]) 8 15 (((((35 - width false 0) - width false 2) - width false 2) - width false 9) - width false 15) (((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 9) - isAnchor 15) (((((10 - cost 0) - cost 2) - cost 2) - cost 9) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk537 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [9]) 9 9 ((((35 - width false 0) - width false 2) - width false 2) - width false 9) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 9) ((((10 - cost 0) - cost 2) - cost 2) - cost 9) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [9]) 8 9 ((((35 - width false 0) - width false 2) - width false 2) - width false 9) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 9) ((((10 - cost 0) - cost 2) - cost 2) - cost 9) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk538
      · exact chk539
      · exact chk540
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk541
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk542 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [10]) 9 10 ((((35 - width false 0) - width false 2) - width false 2) - width false 10) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 10) ((((10 - cost 0) - cost 2) - cost 2) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk543 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [11]) 9 11 ((((35 - width false 0) - width false 2) - width false 2) - width false 11) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 11) ((((10 - cost 0) - cost 2) - cost 2) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk544 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [12]) 9 12 ((((35 - width false 0) - width false 2) - width false 2) - width false 12) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 12) ((((10 - cost 0) - cost 2) - cost 2) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk545 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [13]) 9 13 ((((35 - width false 0) - width false 2) - width false 2) - width false 13) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 13) ((((10 - cost 0) - cost 2) - cost 2) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk546 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [14]) 9 14 ((((35 - width false 0) - width false 2) - width false 2) - width false 14) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 14) ((((10 - cost 0) - cost 2) - cost 2) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk547 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [15]) 9 15 ((((35 - width false 0) - width false 2) - width false 2) - width false 15) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 15) ((((10 - cost 0) - cost 2) - cost 2) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk548 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [16]) 9 16 ((((35 - width false 0) - width false 2) - width false 2) - width false 16) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 16) ((((10 - cost 0) - cost 2) - cost 2) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk549 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [17]) 9 17 ((((35 - width false 0) - width false 2) - width false 2) - width false 17) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 17) ((((10 - cost 0) - cost 2) - cost 2) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk550 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [18]) 9 18 ((((35 - width false 0) - width false 2) - width false 2) - width false 18) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 18) ((((10 - cost 0) - cost 2) - cost 2) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk551 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [19]) 9 19 ((((35 - width false 0) - width false 2) - width false 2) - width false 19) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 19) ((((10 - cost 0) - cost 2) - cost 2) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk552 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [20]) 9 20 ((((35 - width false 0) - width false 2) - width false 2) - width false 20) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 20) ((((10 - cost 0) - cost 2) - cost 2) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk553 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [21]) 9 21 ((((35 - width false 0) - width false 2) - width false 2) - width false 21) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 21) ((((10 - cost 0) - cost 2) - cost 2) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk554 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [2]) ++ [22]) 9 22 ((((35 - width false 0) - width false 2) - width false 2) - width false 22) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 22) ((((10 - cost 0) - cost 2) - cost 2) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk529 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [2]) 10 2 (((35 - width false 0) - width false 2) - width false 2) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) (((10 - cost 0) - cost 2) - cost 2) = true :=
  checkFrom_split false ((([] ++ [0]) ++ [2]) ++ [2]) 9 2 (((35 - width false 0) - width false 2) - width false 2) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) (((10 - cost 0) - cost 2) - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk530
      · exact chk531
      · exact chk532
      · exact chk533
      · exact chk534
      · exact chk535
      · exact chk536
      · exact chk537
      · exact chk542
      · exact chk543
      · exact chk544
      · exact chk545
      · exact chk546
      · exact chk547
      · exact chk548
      · exact chk549
      · exact chk550
      · exact chk551
      · exact chk552
      · exact chk553
      · exact chk554
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk556 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [3]) 9 3 ((((35 - width false 0) - width false 2) - width false 3) - width false 3) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 3) ((((10 - cost 0) - cost 2) - cost 3) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk557 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [4]) 9 4 ((((35 - width false 0) - width false 2) - width false 3) - width false 4) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 4) ((((10 - cost 0) - cost 2) - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk558 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [5]) 9 5 ((((35 - width false 0) - width false 2) - width false 3) - width false 5) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 5) ((((10 - cost 0) - cost 2) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk559 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [6]) 9 6 ((((35 - width false 0) - width false 2) - width false 3) - width false 6) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 6) ((((10 - cost 0) - cost 2) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk560 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [7]) 9 7 ((((35 - width false 0) - width false 2) - width false 3) - width false 7) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 7) ((((10 - cost 0) - cost 2) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk561 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [8]) 9 8 ((((35 - width false 0) - width false 2) - width false 3) - width false 8) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 8) ((((10 - cost 0) - cost 2) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk562 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [9]) 9 9 ((((35 - width false 0) - width false 2) - width false 3) - width false 9) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 9) ((((10 - cost 0) - cost 2) - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk563 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [10]) 9 10 ((((35 - width false 0) - width false 2) - width false 3) - width false 10) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 10) ((((10 - cost 0) - cost 2) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk564 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [11]) 9 11 ((((35 - width false 0) - width false 2) - width false 3) - width false 11) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 11) ((((10 - cost 0) - cost 2) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk565 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [12]) 9 12 ((((35 - width false 0) - width false 2) - width false 3) - width false 12) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 12) ((((10 - cost 0) - cost 2) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk566 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [13]) 9 13 ((((35 - width false 0) - width false 2) - width false 3) - width false 13) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 13) ((((10 - cost 0) - cost 2) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk567 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [14]) 9 14 ((((35 - width false 0) - width false 2) - width false 3) - width false 14) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 14) ((((10 - cost 0) - cost 2) - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk568 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [15]) 9 15 ((((35 - width false 0) - width false 2) - width false 3) - width false 15) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 15) ((((10 - cost 0) - cost 2) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk569 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [16]) 9 16 ((((35 - width false 0) - width false 2) - width false 3) - width false 16) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 16) ((((10 - cost 0) - cost 2) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk570 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [17]) 9 17 ((((35 - width false 0) - width false 2) - width false 3) - width false 17) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 17) ((((10 - cost 0) - cost 2) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk571 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [18]) 9 18 ((((35 - width false 0) - width false 2) - width false 3) - width false 18) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 18) ((((10 - cost 0) - cost 2) - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk572 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [19]) 9 19 ((((35 - width false 0) - width false 2) - width false 3) - width false 19) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 19) ((((10 - cost 0) - cost 2) - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk573 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [20]) 9 20 ((((35 - width false 0) - width false 2) - width false 3) - width false 20) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 20) ((((10 - cost 0) - cost 2) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk574 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [21]) 9 21 ((((35 - width false 0) - width false 2) - width false 3) - width false 21) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 21) ((((10 - cost 0) - cost 2) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk575 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [3]) ++ [22]) 9 22 ((((35 - width false 0) - width false 2) - width false 3) - width false 22) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 3) - isAnchor 22) ((((10 - cost 0) - cost 2) - cost 3) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk555 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [3]) 10 3 (((35 - width false 0) - width false 2) - width false 3) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 3) (((10 - cost 0) - cost 2) - cost 3) = true :=
  checkFrom_split false ((([] ++ [0]) ++ [2]) ++ [3]) 9 3 (((35 - width false 0) - width false 2) - width false 3) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 3) (((10 - cost 0) - cost 2) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk556
      · exact chk557
      · exact chk558
      · exact chk559
      · exact chk560
      · exact chk561
      · exact chk562
      · exact chk563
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
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk577 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [4]) ++ [4]) 9 4 ((((35 - width false 0) - width false 2) - width false 4) - width false 4) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 4) ((((10 - cost 0) - cost 2) - cost 4) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk578 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [4]) ++ [5]) 9 5 ((((35 - width false 0) - width false 2) - width false 4) - width false 5) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 5) ((((10 - cost 0) - cost 2) - cost 4) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk579 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [4]) ++ [6]) 9 6 ((((35 - width false 0) - width false 2) - width false 4) - width false 6) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 6) ((((10 - cost 0) - cost 2) - cost 4) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk580 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [4]) ++ [7]) 9 7 ((((35 - width false 0) - width false 2) - width false 4) - width false 7) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 7) ((((10 - cost 0) - cost 2) - cost 4) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk581 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [4]) ++ [8]) 9 8 ((((35 - width false 0) - width false 2) - width false 4) - width false 8) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 8) ((((10 - cost 0) - cost 2) - cost 4) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk582 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [4]) ++ [9]) 9 9 ((((35 - width false 0) - width false 2) - width false 4) - width false 9) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 9) ((((10 - cost 0) - cost 2) - cost 4) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk583 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [4]) ++ [10]) 9 10 ((((35 - width false 0) - width false 2) - width false 4) - width false 10) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 10) ((((10 - cost 0) - cost 2) - cost 4) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk584 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [4]) ++ [11]) 9 11 ((((35 - width false 0) - width false 2) - width false 4) - width false 11) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 11) ((((10 - cost 0) - cost 2) - cost 4) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk585 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [4]) ++ [12]) 9 12 ((((35 - width false 0) - width false 2) - width false 4) - width false 12) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 12) ((((10 - cost 0) - cost 2) - cost 4) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk586 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [4]) ++ [13]) 9 13 ((((35 - width false 0) - width false 2) - width false 4) - width false 13) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 13) ((((10 - cost 0) - cost 2) - cost 4) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk587 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [4]) ++ [14]) 9 14 ((((35 - width false 0) - width false 2) - width false 4) - width false 14) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 14) ((((10 - cost 0) - cost 2) - cost 4) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk588 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [4]) ++ [15]) 9 15 ((((35 - width false 0) - width false 2) - width false 4) - width false 15) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 15) ((((10 - cost 0) - cost 2) - cost 4) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk589 : checkFrom false (((([] ++ [0]) ++ [2]) ++ [4]) ++ [16]) 9 16 ((((35 - width false 0) - width false 2) - width false 4) - width false 16) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 4) - isAnchor 16) ((((10 - cost 0) - cost 2) - cost 4) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk576 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [4]) 10 4 (((35 - width false 0) - width false 2) - width false 4) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 4) (((10 - cost 0) - cost 2) - cost 4) = true :=
  checkFrom_split false ((([] ++ [0]) ++ [2]) ++ [4]) 9 4 (((35 - width false 0) - width false 2) - width false 4) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 4) (((10 - cost 0) - cost 2) - cost 4) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk590 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [5]) 10 5 (((35 - width false 0) - width false 2) - width false 5) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 5) (((10 - cost 0) - cost 2) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk591 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [6]) 10 6 (((35 - width false 0) - width false 2) - width false 6) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 6) (((10 - cost 0) - cost 2) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk592 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [7]) 10 7 (((35 - width false 0) - width false 2) - width false 7) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 7) (((10 - cost 0) - cost 2) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk593 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [8]) 10 8 (((35 - width false 0) - width false 2) - width false 8) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 8) (((10 - cost 0) - cost 2) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk594 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [9]) 10 9 (((35 - width false 0) - width false 2) - width false 9) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 9) (((10 - cost 0) - cost 2) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk595 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [10]) 10 10 (((35 - width false 0) - width false 2) - width false 10) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 10) (((10 - cost 0) - cost 2) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk596 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [11]) 10 11 (((35 - width false 0) - width false 2) - width false 11) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 11) (((10 - cost 0) - cost 2) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk597 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [12]) 10 12 (((35 - width false 0) - width false 2) - width false 12) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 12) (((10 - cost 0) - cost 2) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk598 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [13]) 10 13 (((35 - width false 0) - width false 2) - width false 13) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 13) (((10 - cost 0) - cost 2) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk599 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [14]) 10 14 (((35 - width false 0) - width false 2) - width false 14) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 14) (((10 - cost 0) - cost 2) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk600 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [15]) 10 15 (((35 - width false 0) - width false 2) - width false 15) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 15) (((10 - cost 0) - cost 2) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk601 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [16]) 10 16 (((35 - width false 0) - width false 2) - width false 16) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 16) (((10 - cost 0) - cost 2) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk602 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [17]) 10 17 (((35 - width false 0) - width false 2) - width false 17) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 17) (((10 - cost 0) - cost 2) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk603 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [18]) 10 18 (((35 - width false 0) - width false 2) - width false 18) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 18) (((10 - cost 0) - cost 2) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk604 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [19]) 10 19 (((35 - width false 0) - width false 2) - width false 19) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 19) (((10 - cost 0) - cost 2) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk605 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [20]) 10 20 (((35 - width false 0) - width false 2) - width false 20) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 20) (((10 - cost 0) - cost 2) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk606 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [21]) 10 21 (((35 - width false 0) - width false 2) - width false 21) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 21) (((10 - cost 0) - cost 2) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk607 : checkFrom false ((([] ++ [0]) ++ [2]) ++ [22]) 10 22 (((35 - width false 0) - width false 2) - width false 22) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 22) (((10 - cost 0) - cost 2) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk528 : checkFrom false (([] ++ [0]) ++ [2]) 11 2 ((35 - width false 0) - width false 2) ((7 - isAnchor 0) - isAnchor 2) ((10 - cost 0) - cost 2) = true :=
  checkFrom_split false (([] ++ [0]) ++ [2]) 10 2 ((35 - width false 0) - width false 2) ((7 - isAnchor 0) - isAnchor 2) ((10 - cost 0) - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk529
      · exact chk555
      · exact chk576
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
      · exact chk602
      · exact chk603
      · exact chk604
      · exact chk605
      · exact chk606
      · exact chk607
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk611 : checkFrom false ((((([] ++ [0]) ++ [3]) ++ [3]) ++ [3]) ++ [3]) 8 3 (((((35 - width false 0) - width false 3) - width false 3) - width false 3) - width false 3) (((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 3) (((((10 - cost 0) - cost 3) - cost 3) - cost 3) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk612 : checkFrom false ((((([] ++ [0]) ++ [3]) ++ [3]) ++ [3]) ++ [4]) 8 4 (((((35 - width false 0) - width false 3) - width false 3) - width false 3) - width false 4) (((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 4) (((((10 - cost 0) - cost 3) - cost 3) - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk613 : checkFrom false ((((([] ++ [0]) ++ [3]) ++ [3]) ++ [3]) ++ [5]) 8 5 (((((35 - width false 0) - width false 3) - width false 3) - width false 3) - width false 5) (((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 5) (((((10 - cost 0) - cost 3) - cost 3) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk614 : checkFrom false ((((([] ++ [0]) ++ [3]) ++ [3]) ++ [3]) ++ [6]) 8 6 (((((35 - width false 0) - width false 3) - width false 3) - width false 3) - width false 6) (((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 6) (((((10 - cost 0) - cost 3) - cost 3) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk615 : checkFrom false ((((([] ++ [0]) ++ [3]) ++ [3]) ++ [3]) ++ [7]) 8 7 (((((35 - width false 0) - width false 3) - width false 3) - width false 3) - width false 7) (((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 7) (((((10 - cost 0) - cost 3) - cost 3) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk616 : checkFrom false ((((([] ++ [0]) ++ [3]) ++ [3]) ++ [3]) ++ [8]) 8 8 (((((35 - width false 0) - width false 3) - width false 3) - width false 3) - width false 8) (((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 8) (((((10 - cost 0) - cost 3) - cost 3) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk617 : checkFrom false ((((([] ++ [0]) ++ [3]) ++ [3]) ++ [3]) ++ [10]) 8 10 (((((35 - width false 0) - width false 3) - width false 3) - width false 3) - width false 10) (((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 10) (((((10 - cost 0) - cost 3) - cost 3) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk618 : checkFrom false ((((([] ++ [0]) ++ [3]) ++ [3]) ++ [3]) ++ [11]) 8 11 (((((35 - width false 0) - width false 3) - width false 3) - width false 3) - width false 11) (((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 11) (((((10 - cost 0) - cost 3) - cost 3) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk619 : checkFrom false ((((([] ++ [0]) ++ [3]) ++ [3]) ++ [3]) ++ [12]) 8 12 (((((35 - width false 0) - width false 3) - width false 3) - width false 3) - width false 12) (((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 12) (((((10 - cost 0) - cost 3) - cost 3) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk620 : checkFrom false ((((([] ++ [0]) ++ [3]) ++ [3]) ++ [3]) ++ [13]) 8 13 (((((35 - width false 0) - width false 3) - width false 3) - width false 3) - width false 13) (((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 13) (((((10 - cost 0) - cost 3) - cost 3) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk621 : checkFrom false ((((([] ++ [0]) ++ [3]) ++ [3]) ++ [3]) ++ [15]) 8 15 (((((35 - width false 0) - width false 3) - width false 3) - width false 3) - width false 15) (((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 15) (((((10 - cost 0) - cost 3) - cost 3) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk622 : checkFrom false ((((([] ++ [0]) ++ [3]) ++ [3]) ++ [3]) ++ [16]) 8 16 (((((35 - width false 0) - width false 3) - width false 3) - width false 3) - width false 16) (((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 16) (((((10 - cost 0) - cost 3) - cost 3) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk623 : checkFrom false ((((([] ++ [0]) ++ [3]) ++ [3]) ++ [3]) ++ [17]) 8 17 (((((35 - width false 0) - width false 3) - width false 3) - width false 3) - width false 17) (((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 17) (((((10 - cost 0) - cost 3) - cost 3) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk624 : checkFrom false ((((([] ++ [0]) ++ [3]) ++ [3]) ++ [3]) ++ [19]) 8 19 (((((35 - width false 0) - width false 3) - width false 3) - width false 3) - width false 19) (((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 19) (((((10 - cost 0) - cost 3) - cost 3) - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk625 : checkFrom false ((((([] ++ [0]) ++ [3]) ++ [3]) ++ [3]) ++ [20]) 8 20 (((((35 - width false 0) - width false 3) - width false 3) - width false 3) - width false 20) (((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 20) (((((10 - cost 0) - cost 3) - cost 3) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk626 : checkFrom false ((((([] ++ [0]) ++ [3]) ++ [3]) ++ [3]) ++ [21]) 8 21 (((((35 - width false 0) - width false 3) - width false 3) - width false 3) - width false 21) (((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 21) (((((10 - cost 0) - cost 3) - cost 3) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk610 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [3]) 9 3 ((((35 - width false 0) - width false 3) - width false 3) - width false 3) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 3) ((((10 - cost 0) - cost 3) - cost 3) - cost 3) = true :=
  checkFrom_split false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [3]) 8 3 ((((35 - width false 0) - width false 3) - width false 3) - width false 3) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 3) ((((10 - cost 0) - cost 3) - cost 3) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk611
      · exact chk612
      · exact chk613
      · exact chk614
      · exact chk615
      · exact chk616
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk617
      · exact chk618
      · exact chk619
      · exact chk620
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk621
      · exact chk622
      · exact chk623
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk624
      · exact chk625
      · exact chk626
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk627 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [4]) 9 4 ((((35 - width false 0) - width false 3) - width false 3) - width false 4) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 4) ((((10 - cost 0) - cost 3) - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk628 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [5]) 9 5 ((((35 - width false 0) - width false 3) - width false 3) - width false 5) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 5) ((((10 - cost 0) - cost 3) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk629 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [6]) 9 6 ((((35 - width false 0) - width false 3) - width false 3) - width false 6) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 6) ((((10 - cost 0) - cost 3) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk630 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [7]) 9 7 ((((35 - width false 0) - width false 3) - width false 3) - width false 7) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 7) ((((10 - cost 0) - cost 3) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk631 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [8]) 9 8 ((((35 - width false 0) - width false 3) - width false 3) - width false 8) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 8) ((((10 - cost 0) - cost 3) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk632 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [9]) 9 9 ((((35 - width false 0) - width false 3) - width false 3) - width false 9) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 9) ((((10 - cost 0) - cost 3) - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk633 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [10]) 9 10 ((((35 - width false 0) - width false 3) - width false 3) - width false 10) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 10) ((((10 - cost 0) - cost 3) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk634 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [11]) 9 11 ((((35 - width false 0) - width false 3) - width false 3) - width false 11) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 11) ((((10 - cost 0) - cost 3) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk635 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [12]) 9 12 ((((35 - width false 0) - width false 3) - width false 3) - width false 12) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 12) ((((10 - cost 0) - cost 3) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk636 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [13]) 9 13 ((((35 - width false 0) - width false 3) - width false 3) - width false 13) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 13) ((((10 - cost 0) - cost 3) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk637 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [14]) 9 14 ((((35 - width false 0) - width false 3) - width false 3) - width false 14) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 14) ((((10 - cost 0) - cost 3) - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk638 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [15]) 9 15 ((((35 - width false 0) - width false 3) - width false 3) - width false 15) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 15) ((((10 - cost 0) - cost 3) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk639 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [16]) 9 16 ((((35 - width false 0) - width false 3) - width false 3) - width false 16) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 16) ((((10 - cost 0) - cost 3) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk640 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [17]) 9 17 ((((35 - width false 0) - width false 3) - width false 3) - width false 17) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 17) ((((10 - cost 0) - cost 3) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk641 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [18]) 9 18 ((((35 - width false 0) - width false 3) - width false 3) - width false 18) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 18) ((((10 - cost 0) - cost 3) - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk642 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [19]) 9 19 ((((35 - width false 0) - width false 3) - width false 3) - width false 19) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 19) ((((10 - cost 0) - cost 3) - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk643 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [20]) 9 20 ((((35 - width false 0) - width false 3) - width false 3) - width false 20) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 20) ((((10 - cost 0) - cost 3) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk644 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [21]) 9 21 ((((35 - width false 0) - width false 3) - width false 3) - width false 21) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 21) ((((10 - cost 0) - cost 3) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk645 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [3]) ++ [22]) 9 22 ((((35 - width false 0) - width false 3) - width false 3) - width false 22) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) - isAnchor 22) ((((10 - cost 0) - cost 3) - cost 3) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk609 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [3]) 10 3 (((35 - width false 0) - width false 3) - width false 3) (((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) (((10 - cost 0) - cost 3) - cost 3) = true :=
  checkFrom_split false ((([] ++ [0]) ++ [3]) ++ [3]) 9 3 (((35 - width false 0) - width false 3) - width false 3) (((7 - isAnchor 0) - isAnchor 3) - isAnchor 3) (((10 - cost 0) - cost 3) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk610
      · exact chk627
      · exact chk628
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
      · exact chk641
      · exact chk642
      · exact chk643
      · exact chk644
      · exact chk645
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk647 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [4]) ++ [4]) 9 4 ((((35 - width false 0) - width false 3) - width false 4) - width false 4) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 4) - isAnchor 4) ((((10 - cost 0) - cost 3) - cost 4) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk648 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [4]) ++ [5]) 9 5 ((((35 - width false 0) - width false 3) - width false 4) - width false 5) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 4) - isAnchor 5) ((((10 - cost 0) - cost 3) - cost 4) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk649 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [4]) ++ [6]) 9 6 ((((35 - width false 0) - width false 3) - width false 4) - width false 6) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 4) - isAnchor 6) ((((10 - cost 0) - cost 3) - cost 4) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk650 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [4]) ++ [7]) 9 7 ((((35 - width false 0) - width false 3) - width false 4) - width false 7) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 4) - isAnchor 7) ((((10 - cost 0) - cost 3) - cost 4) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk651 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [4]) ++ [8]) 9 8 ((((35 - width false 0) - width false 3) - width false 4) - width false 8) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 4) - isAnchor 8) ((((10 - cost 0) - cost 3) - cost 4) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk652 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [4]) ++ [9]) 9 9 ((((35 - width false 0) - width false 3) - width false 4) - width false 9) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 4) - isAnchor 9) ((((10 - cost 0) - cost 3) - cost 4) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk653 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [4]) ++ [10]) 9 10 ((((35 - width false 0) - width false 3) - width false 4) - width false 10) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 4) - isAnchor 10) ((((10 - cost 0) - cost 3) - cost 4) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk654 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [4]) ++ [11]) 9 11 ((((35 - width false 0) - width false 3) - width false 4) - width false 11) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 4) - isAnchor 11) ((((10 - cost 0) - cost 3) - cost 4) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk655 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [4]) ++ [12]) 9 12 ((((35 - width false 0) - width false 3) - width false 4) - width false 12) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 4) - isAnchor 12) ((((10 - cost 0) - cost 3) - cost 4) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk656 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [4]) ++ [13]) 9 13 ((((35 - width false 0) - width false 3) - width false 4) - width false 13) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 4) - isAnchor 13) ((((10 - cost 0) - cost 3) - cost 4) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk657 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [4]) ++ [14]) 9 14 ((((35 - width false 0) - width false 3) - width false 4) - width false 14) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 4) - isAnchor 14) ((((10 - cost 0) - cost 3) - cost 4) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk658 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [4]) ++ [15]) 9 15 ((((35 - width false 0) - width false 3) - width false 4) - width false 15) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 4) - isAnchor 15) ((((10 - cost 0) - cost 3) - cost 4) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk659 : checkFrom false (((([] ++ [0]) ++ [3]) ++ [4]) ++ [16]) 9 16 ((((35 - width false 0) - width false 3) - width false 4) - width false 16) ((((7 - isAnchor 0) - isAnchor 3) - isAnchor 4) - isAnchor 16) ((((10 - cost 0) - cost 3) - cost 4) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk646 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [4]) 10 4 (((35 - width false 0) - width false 3) - width false 4) (((7 - isAnchor 0) - isAnchor 3) - isAnchor 4) (((10 - cost 0) - cost 3) - cost 4) = true :=
  checkFrom_split false ((([] ++ [0]) ++ [3]) ++ [4]) 9 4 (((35 - width false 0) - width false 3) - width false 4) (((7 - isAnchor 0) - isAnchor 3) - isAnchor 4) (((10 - cost 0) - cost 3) - cost 4) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk647
      · exact chk648
      · exact chk649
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
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk660 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [5]) 10 5 (((35 - width false 0) - width false 3) - width false 5) (((7 - isAnchor 0) - isAnchor 3) - isAnchor 5) (((10 - cost 0) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk661 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [6]) 10 6 (((35 - width false 0) - width false 3) - width false 6) (((7 - isAnchor 0) - isAnchor 3) - isAnchor 6) (((10 - cost 0) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk662 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [7]) 10 7 (((35 - width false 0) - width false 3) - width false 7) (((7 - isAnchor 0) - isAnchor 3) - isAnchor 7) (((10 - cost 0) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk663 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [8]) 10 8 (((35 - width false 0) - width false 3) - width false 8) (((7 - isAnchor 0) - isAnchor 3) - isAnchor 8) (((10 - cost 0) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk664 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [9]) 10 9 (((35 - width false 0) - width false 3) - width false 9) (((7 - isAnchor 0) - isAnchor 3) - isAnchor 9) (((10 - cost 0) - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk665 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [10]) 10 10 (((35 - width false 0) - width false 3) - width false 10) (((7 - isAnchor 0) - isAnchor 3) - isAnchor 10) (((10 - cost 0) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk666 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [11]) 10 11 (((35 - width false 0) - width false 3) - width false 11) (((7 - isAnchor 0) - isAnchor 3) - isAnchor 11) (((10 - cost 0) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk667 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [12]) 10 12 (((35 - width false 0) - width false 3) - width false 12) (((7 - isAnchor 0) - isAnchor 3) - isAnchor 12) (((10 - cost 0) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk668 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [13]) 10 13 (((35 - width false 0) - width false 3) - width false 13) (((7 - isAnchor 0) - isAnchor 3) - isAnchor 13) (((10 - cost 0) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk669 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [14]) 10 14 (((35 - width false 0) - width false 3) - width false 14) (((7 - isAnchor 0) - isAnchor 3) - isAnchor 14) (((10 - cost 0) - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk670 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [15]) 10 15 (((35 - width false 0) - width false 3) - width false 15) (((7 - isAnchor 0) - isAnchor 3) - isAnchor 15) (((10 - cost 0) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk671 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [16]) 10 16 (((35 - width false 0) - width false 3) - width false 16) (((7 - isAnchor 0) - isAnchor 3) - isAnchor 16) (((10 - cost 0) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk672 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [17]) 10 17 (((35 - width false 0) - width false 3) - width false 17) (((7 - isAnchor 0) - isAnchor 3) - isAnchor 17) (((10 - cost 0) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk673 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [18]) 10 18 (((35 - width false 0) - width false 3) - width false 18) (((7 - isAnchor 0) - isAnchor 3) - isAnchor 18) (((10 - cost 0) - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk674 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [19]) 10 19 (((35 - width false 0) - width false 3) - width false 19) (((7 - isAnchor 0) - isAnchor 3) - isAnchor 19) (((10 - cost 0) - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk675 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [20]) 10 20 (((35 - width false 0) - width false 3) - width false 20) (((7 - isAnchor 0) - isAnchor 3) - isAnchor 20) (((10 - cost 0) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk676 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [21]) 10 21 (((35 - width false 0) - width false 3) - width false 21) (((7 - isAnchor 0) - isAnchor 3) - isAnchor 21) (((10 - cost 0) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk677 : checkFrom false ((([] ++ [0]) ++ [3]) ++ [22]) 10 22 (((35 - width false 0) - width false 3) - width false 22) (((7 - isAnchor 0) - isAnchor 3) - isAnchor 22) (((10 - cost 0) - cost 3) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk608 : checkFrom false (([] ++ [0]) ++ [3]) 11 3 ((35 - width false 0) - width false 3) ((7 - isAnchor 0) - isAnchor 3) ((10 - cost 0) - cost 3) = true :=
  checkFrom_split false (([] ++ [0]) ++ [3]) 10 3 ((35 - width false 0) - width false 3) ((7 - isAnchor 0) - isAnchor 3) ((10 - cost 0) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk609
      · exact chk646
      · exact chk660
      · exact chk661
      · exact chk662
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
      · exact chk674
      · exact chk675
      · exact chk676
      · exact chk677
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk680 : checkFrom false (((([] ++ [0]) ++ [4]) ++ [4]) ++ [4]) 9 4 ((((35 - width false 0) - width false 4) - width false 4) - width false 4) ((((7 - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 4) ((((10 - cost 0) - cost 4) - cost 4) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk681 : checkFrom false (((([] ++ [0]) ++ [4]) ++ [4]) ++ [5]) 9 5 ((((35 - width false 0) - width false 4) - width false 4) - width false 5) ((((7 - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 5) ((((10 - cost 0) - cost 4) - cost 4) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk682 : checkFrom false (((([] ++ [0]) ++ [4]) ++ [4]) ++ [6]) 9 6 ((((35 - width false 0) - width false 4) - width false 4) - width false 6) ((((7 - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 6) ((((10 - cost 0) - cost 4) - cost 4) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk683 : checkFrom false (((([] ++ [0]) ++ [4]) ++ [4]) ++ [7]) 9 7 ((((35 - width false 0) - width false 4) - width false 4) - width false 7) ((((7 - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 7) ((((10 - cost 0) - cost 4) - cost 4) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk684 : checkFrom false (((([] ++ [0]) ++ [4]) ++ [4]) ++ [8]) 9 8 ((((35 - width false 0) - width false 4) - width false 4) - width false 8) ((((7 - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 8) ((((10 - cost 0) - cost 4) - cost 4) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk685 : checkFrom false (((([] ++ [0]) ++ [4]) ++ [4]) ++ [9]) 9 9 ((((35 - width false 0) - width false 4) - width false 4) - width false 9) ((((7 - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 9) ((((10 - cost 0) - cost 4) - cost 4) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk686 : checkFrom false (((([] ++ [0]) ++ [4]) ++ [4]) ++ [10]) 9 10 ((((35 - width false 0) - width false 4) - width false 4) - width false 10) ((((7 - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 10) ((((10 - cost 0) - cost 4) - cost 4) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk687 : checkFrom false (((([] ++ [0]) ++ [4]) ++ [4]) ++ [11]) 9 11 ((((35 - width false 0) - width false 4) - width false 4) - width false 11) ((((7 - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 11) ((((10 - cost 0) - cost 4) - cost 4) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk688 : checkFrom false (((([] ++ [0]) ++ [4]) ++ [4]) ++ [12]) 9 12 ((((35 - width false 0) - width false 4) - width false 4) - width false 12) ((((7 - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 12) ((((10 - cost 0) - cost 4) - cost 4) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk689 : checkFrom false (((([] ++ [0]) ++ [4]) ++ [4]) ++ [13]) 9 13 ((((35 - width false 0) - width false 4) - width false 4) - width false 13) ((((7 - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 13) ((((10 - cost 0) - cost 4) - cost 4) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk690 : checkFrom false (((([] ++ [0]) ++ [4]) ++ [4]) ++ [14]) 9 14 ((((35 - width false 0) - width false 4) - width false 4) - width false 14) ((((7 - isAnchor 0) - isAnchor 4) - isAnchor 4) - isAnchor 14) ((((10 - cost 0) - cost 4) - cost 4) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk679 : checkFrom false ((([] ++ [0]) ++ [4]) ++ [4]) 10 4 (((35 - width false 0) - width false 4) - width false 4) (((7 - isAnchor 0) - isAnchor 4) - isAnchor 4) (((10 - cost 0) - cost 4) - cost 4) = true :=
  checkFrom_split false ((([] ++ [0]) ++ [4]) ++ [4]) 9 4 (((35 - width false 0) - width false 4) - width false 4) (((7 - isAnchor 0) - isAnchor 4) - isAnchor 4) (((10 - cost 0) - cost 4) - cost 4) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk691 : checkFrom false ((([] ++ [0]) ++ [4]) ++ [5]) 10 5 (((35 - width false 0) - width false 4) - width false 5) (((7 - isAnchor 0) - isAnchor 4) - isAnchor 5) (((10 - cost 0) - cost 4) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk692 : checkFrom false ((([] ++ [0]) ++ [4]) ++ [6]) 10 6 (((35 - width false 0) - width false 4) - width false 6) (((7 - isAnchor 0) - isAnchor 4) - isAnchor 6) (((10 - cost 0) - cost 4) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk693 : checkFrom false ((([] ++ [0]) ++ [4]) ++ [7]) 10 7 (((35 - width false 0) - width false 4) - width false 7) (((7 - isAnchor 0) - isAnchor 4) - isAnchor 7) (((10 - cost 0) - cost 4) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk694 : checkFrom false ((([] ++ [0]) ++ [4]) ++ [8]) 10 8 (((35 - width false 0) - width false 4) - width false 8) (((7 - isAnchor 0) - isAnchor 4) - isAnchor 8) (((10 - cost 0) - cost 4) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk695 : checkFrom false ((([] ++ [0]) ++ [4]) ++ [9]) 10 9 (((35 - width false 0) - width false 4) - width false 9) (((7 - isAnchor 0) - isAnchor 4) - isAnchor 9) (((10 - cost 0) - cost 4) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk696 : checkFrom false ((([] ++ [0]) ++ [4]) ++ [10]) 10 10 (((35 - width false 0) - width false 4) - width false 10) (((7 - isAnchor 0) - isAnchor 4) - isAnchor 10) (((10 - cost 0) - cost 4) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk697 : checkFrom false ((([] ++ [0]) ++ [4]) ++ [11]) 10 11 (((35 - width false 0) - width false 4) - width false 11) (((7 - isAnchor 0) - isAnchor 4) - isAnchor 11) (((10 - cost 0) - cost 4) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk698 : checkFrom false ((([] ++ [0]) ++ [4]) ++ [12]) 10 12 (((35 - width false 0) - width false 4) - width false 12) (((7 - isAnchor 0) - isAnchor 4) - isAnchor 12) (((10 - cost 0) - cost 4) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk699 : checkFrom false ((([] ++ [0]) ++ [4]) ++ [13]) 10 13 (((35 - width false 0) - width false 4) - width false 13) (((7 - isAnchor 0) - isAnchor 4) - isAnchor 13) (((10 - cost 0) - cost 4) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk700 : checkFrom false ((([] ++ [0]) ++ [4]) ++ [14]) 10 14 (((35 - width false 0) - width false 4) - width false 14) (((7 - isAnchor 0) - isAnchor 4) - isAnchor 14) (((10 - cost 0) - cost 4) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk701 : checkFrom false ((([] ++ [0]) ++ [4]) ++ [15]) 10 15 (((35 - width false 0) - width false 4) - width false 15) (((7 - isAnchor 0) - isAnchor 4) - isAnchor 15) (((10 - cost 0) - cost 4) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk702 : checkFrom false ((([] ++ [0]) ++ [4]) ++ [16]) 10 16 (((35 - width false 0) - width false 4) - width false 16) (((7 - isAnchor 0) - isAnchor 4) - isAnchor 16) (((10 - cost 0) - cost 4) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk678 : checkFrom false (([] ++ [0]) ++ [4]) 11 4 ((35 - width false 0) - width false 4) ((7 - isAnchor 0) - isAnchor 4) ((10 - cost 0) - cost 4) = true :=
  checkFrom_split false (([] ++ [0]) ++ [4]) 10 4 ((35 - width false 0) - width false 4) ((7 - isAnchor 0) - isAnchor 4) ((10 - cost 0) - cost 4) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk679
      · exact chk691
      · exact chk692
      · exact chk693
      · exact chk694
      · exact chk695
      · exact chk696
      · exact chk697
      · exact chk698
      · exact chk699
      · exact chk700
      · exact chk701
      · exact chk702
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk703 : checkFrom false (([] ++ [0]) ++ [5]) 11 5 ((35 - width false 0) - width false 5) ((7 - isAnchor 0) - isAnchor 5) ((10 - cost 0) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk704 : checkFrom false (([] ++ [0]) ++ [6]) 11 6 ((35 - width false 0) - width false 6) ((7 - isAnchor 0) - isAnchor 6) ((10 - cost 0) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk705 : checkFrom false (([] ++ [0]) ++ [7]) 11 7 ((35 - width false 0) - width false 7) ((7 - isAnchor 0) - isAnchor 7) ((10 - cost 0) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk706 : checkFrom false (([] ++ [0]) ++ [8]) 11 8 ((35 - width false 0) - width false 8) ((7 - isAnchor 0) - isAnchor 8) ((10 - cost 0) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk707 : checkFrom false (([] ++ [0]) ++ [9]) 11 9 ((35 - width false 0) - width false 9) ((7 - isAnchor 0) - isAnchor 9) ((10 - cost 0) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk708 : checkFrom false (([] ++ [0]) ++ [10]) 11 10 ((35 - width false 0) - width false 10) ((7 - isAnchor 0) - isAnchor 10) ((10 - cost 0) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk709 : checkFrom false (([] ++ [0]) ++ [11]) 11 11 ((35 - width false 0) - width false 11) ((7 - isAnchor 0) - isAnchor 11) ((10 - cost 0) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk710 : checkFrom false (([] ++ [0]) ++ [12]) 11 12 ((35 - width false 0) - width false 12) ((7 - isAnchor 0) - isAnchor 12) ((10 - cost 0) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk711 : checkFrom false (([] ++ [0]) ++ [13]) 11 13 ((35 - width false 0) - width false 13) ((7 - isAnchor 0) - isAnchor 13) ((10 - cost 0) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk712 : checkFrom false (([] ++ [0]) ++ [14]) 11 14 ((35 - width false 0) - width false 14) ((7 - isAnchor 0) - isAnchor 14) ((10 - cost 0) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk713 : checkFrom false (([] ++ [0]) ++ [15]) 11 15 ((35 - width false 0) - width false 15) ((7 - isAnchor 0) - isAnchor 15) ((10 - cost 0) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk714 : checkFrom false (([] ++ [0]) ++ [16]) 11 16 ((35 - width false 0) - width false 16) ((7 - isAnchor 0) - isAnchor 16) ((10 - cost 0) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk715 : checkFrom false (([] ++ [0]) ++ [17]) 11 17 ((35 - width false 0) - width false 17) ((7 - isAnchor 0) - isAnchor 17) ((10 - cost 0) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk716 : checkFrom false (([] ++ [0]) ++ [18]) 11 18 ((35 - width false 0) - width false 18) ((7 - isAnchor 0) - isAnchor 18) ((10 - cost 0) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk717 : checkFrom false (([] ++ [0]) ++ [19]) 11 19 ((35 - width false 0) - width false 19) ((7 - isAnchor 0) - isAnchor 19) ((10 - cost 0) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk718 : checkFrom false (([] ++ [0]) ++ [20]) 11 20 ((35 - width false 0) - width false 20) ((7 - isAnchor 0) - isAnchor 20) ((10 - cost 0) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk719 : checkFrom false (([] ++ [0]) ++ [21]) 11 21 ((35 - width false 0) - width false 21) ((7 - isAnchor 0) - isAnchor 21) ((10 - cost 0) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk720 : checkFrom false (([] ++ [0]) ++ [22]) 11 22 ((35 - width false 0) - width false 22) ((7 - isAnchor 0) - isAnchor 22) ((10 - cost 0) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk2 : checkFrom false ([] ++ [0]) 12 0 (35 - width false 0) (7 - isAnchor 0) (10 - cost 0) = true :=
  checkFrom_split false ([] ++ [0]) 11 0 (35 - width false 0) (7 - isAnchor 0) (10 - cost 0) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk3
      · exact chk460
      · exact chk528
      · exact chk608
      · exact chk678
      · exact chk703
      · exact chk704
      · exact chk705
      · exact chk706
      · exact chk707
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
theorem chk724 : checkFrom false (((([] ++ [1]) ++ [1]) ++ [1]) ++ [19]) 9 19 ((((35 - width false 1) - width false 1) - width false 1) - width false 19) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 19) ((((10 - cost 1) - cost 1) - cost 1) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk723 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [1]) 10 1 (((35 - width false 1) - width false 1) - width false 1) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) (((10 - cost 1) - cost 1) - cost 1) = true :=
  checkFrom_split false ((([] ++ [1]) ++ [1]) ++ [1]) 9 1 (((35 - width false 1) - width false 1) - width false 1) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) (((10 - cost 1) - cost 1) - cost 1) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk724
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk725 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [2]) 10 2 (((35 - width false 1) - width false 1) - width false 2) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) (((10 - cost 1) - cost 1) - cost 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk727 : checkFrom false (((([] ++ [1]) ++ [1]) ++ [3]) ++ [4]) 9 4 ((((35 - width false 1) - width false 1) - width false 3) - width false 4) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 4) ((((10 - cost 1) - cost 1) - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk728 : checkFrom false (((([] ++ [1]) ++ [1]) ++ [3]) ++ [5]) 9 5 ((((35 - width false 1) - width false 1) - width false 3) - width false 5) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 5) ((((10 - cost 1) - cost 1) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk729 : checkFrom false (((([] ++ [1]) ++ [1]) ++ [3]) ++ [8]) 9 8 ((((35 - width false 1) - width false 1) - width false 3) - width false 8) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 8) ((((10 - cost 1) - cost 1) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk730 : checkFrom false (((([] ++ [1]) ++ [1]) ++ [3]) ++ [10]) 9 10 ((((35 - width false 1) - width false 1) - width false 3) - width false 10) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 10) ((((10 - cost 1) - cost 1) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk731 : checkFrom false (((([] ++ [1]) ++ [1]) ++ [3]) ++ [11]) 9 11 ((((35 - width false 1) - width false 1) - width false 3) - width false 11) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 11) ((((10 - cost 1) - cost 1) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk732 : checkFrom false (((([] ++ [1]) ++ [1]) ++ [3]) ++ [12]) 9 12 ((((35 - width false 1) - width false 1) - width false 3) - width false 12) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 12) ((((10 - cost 1) - cost 1) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk733 : checkFrom false (((([] ++ [1]) ++ [1]) ++ [3]) ++ [15]) 9 15 ((((35 - width false 1) - width false 1) - width false 3) - width false 15) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 15) ((((10 - cost 1) - cost 1) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk734 : checkFrom false (((([] ++ [1]) ++ [1]) ++ [3]) ++ [17]) 9 17 ((((35 - width false 1) - width false 1) - width false 3) - width false 17) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 17) ((((10 - cost 1) - cost 1) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk735 : checkFrom false (((([] ++ [1]) ++ [1]) ++ [3]) ++ [19]) 9 19 ((((35 - width false 1) - width false 1) - width false 3) - width false 19) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 19) ((((10 - cost 1) - cost 1) - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk736 : checkFrom false (((([] ++ [1]) ++ [1]) ++ [3]) ++ [20]) 9 20 ((((35 - width false 1) - width false 1) - width false 3) - width false 20) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 20) ((((10 - cost 1) - cost 1) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk726 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [3]) 10 3 (((35 - width false 1) - width false 1) - width false 3) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) (((10 - cost 1) - cost 1) - cost 3) = true :=
  checkFrom_split false ((([] ++ [1]) ++ [1]) ++ [3]) 9 3 (((35 - width false 1) - width false 1) - width false 3) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) (((10 - cost 1) - cost 1) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk727
      · exact chk728
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk729
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk730
      · exact chk731
      · exact chk732
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk733
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk734
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk735
      · exact chk736
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk737 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [4]) 10 4 (((35 - width false 1) - width false 1) - width false 4) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 4) (((10 - cost 1) - cost 1) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk738 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [5]) 10 5 (((35 - width false 1) - width false 1) - width false 5) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 5) (((10 - cost 1) - cost 1) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk739 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [6]) 10 6 (((35 - width false 1) - width false 1) - width false 6) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 6) (((10 - cost 1) - cost 1) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk740 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [7]) 10 7 (((35 - width false 1) - width false 1) - width false 7) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 7) (((10 - cost 1) - cost 1) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk741 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [8]) 10 8 (((35 - width false 1) - width false 1) - width false 8) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 8) (((10 - cost 1) - cost 1) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk742 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [9]) 10 9 (((35 - width false 1) - width false 1) - width false 9) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 9) (((10 - cost 1) - cost 1) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk743 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [10]) 10 10 (((35 - width false 1) - width false 1) - width false 10) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 10) (((10 - cost 1) - cost 1) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk744 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [11]) 10 11 (((35 - width false 1) - width false 1) - width false 11) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 11) (((10 - cost 1) - cost 1) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk745 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [12]) 10 12 (((35 - width false 1) - width false 1) - width false 12) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 12) (((10 - cost 1) - cost 1) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk746 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [13]) 10 13 (((35 - width false 1) - width false 1) - width false 13) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 13) (((10 - cost 1) - cost 1) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk747 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [14]) 10 14 (((35 - width false 1) - width false 1) - width false 14) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 14) (((10 - cost 1) - cost 1) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk748 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [15]) 10 15 (((35 - width false 1) - width false 1) - width false 15) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 15) (((10 - cost 1) - cost 1) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk749 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [16]) 10 16 (((35 - width false 1) - width false 1) - width false 16) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 16) (((10 - cost 1) - cost 1) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk750 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [17]) 10 17 (((35 - width false 1) - width false 1) - width false 17) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 17) (((10 - cost 1) - cost 1) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk751 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [18]) 10 18 (((35 - width false 1) - width false 1) - width false 18) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 18) (((10 - cost 1) - cost 1) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk752 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [19]) 10 19 (((35 - width false 1) - width false 1) - width false 19) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 19) (((10 - cost 1) - cost 1) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk753 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [20]) 10 20 (((35 - width false 1) - width false 1) - width false 20) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 20) (((10 - cost 1) - cost 1) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk754 : checkFrom false ((([] ++ [1]) ++ [1]) ++ [21]) 10 21 (((35 - width false 1) - width false 1) - width false 21) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 21) (((10 - cost 1) - cost 1) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk722 : checkFrom false (([] ++ [1]) ++ [1]) 11 1 ((35 - width false 1) - width false 1) ((7 - isAnchor 1) - isAnchor 1) ((10 - cost 1) - cost 1) = true :=
  checkFrom_split false (([] ++ [1]) ++ [1]) 10 1 ((35 - width false 1) - width false 1) ((7 - isAnchor 1) - isAnchor 1) ((10 - cost 1) - cost 1) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk723
      · exact chk725
      · exact chk726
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
      · exact chk750
      · exact chk751
      · exact chk752
      · exact chk753
      · exact chk754
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk756 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [2]) 10 2 (((35 - width false 1) - width false 2) - width false 2) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) (((10 - cost 1) - cost 2) - cost 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk757 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [3]) 10 3 (((35 - width false 1) - width false 2) - width false 3) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) (((10 - cost 1) - cost 2) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk758 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [4]) 10 4 (((35 - width false 1) - width false 2) - width false 4) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 4) (((10 - cost 1) - cost 2) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk759 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [5]) 10 5 (((35 - width false 1) - width false 2) - width false 5) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 5) (((10 - cost 1) - cost 2) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk760 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [6]) 10 6 (((35 - width false 1) - width false 2) - width false 6) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 6) (((10 - cost 1) - cost 2) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk761 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [7]) 10 7 (((35 - width false 1) - width false 2) - width false 7) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 7) (((10 - cost 1) - cost 2) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk762 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [8]) 10 8 (((35 - width false 1) - width false 2) - width false 8) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 8) (((10 - cost 1) - cost 2) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk763 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [9]) 10 9 (((35 - width false 1) - width false 2) - width false 9) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 9) (((10 - cost 1) - cost 2) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk764 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [10]) 10 10 (((35 - width false 1) - width false 2) - width false 10) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 10) (((10 - cost 1) - cost 2) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk765 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [11]) 10 11 (((35 - width false 1) - width false 2) - width false 11) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 11) (((10 - cost 1) - cost 2) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk766 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [12]) 10 12 (((35 - width false 1) - width false 2) - width false 12) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 12) (((10 - cost 1) - cost 2) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk767 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [13]) 10 13 (((35 - width false 1) - width false 2) - width false 13) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 13) (((10 - cost 1) - cost 2) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk768 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [14]) 10 14 (((35 - width false 1) - width false 2) - width false 14) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 14) (((10 - cost 1) - cost 2) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk769 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [15]) 10 15 (((35 - width false 1) - width false 2) - width false 15) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 15) (((10 - cost 1) - cost 2) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk770 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [16]) 10 16 (((35 - width false 1) - width false 2) - width false 16) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 16) (((10 - cost 1) - cost 2) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk771 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [17]) 10 17 (((35 - width false 1) - width false 2) - width false 17) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 17) (((10 - cost 1) - cost 2) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk772 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [18]) 10 18 (((35 - width false 1) - width false 2) - width false 18) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 18) (((10 - cost 1) - cost 2) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk773 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [19]) 10 19 (((35 - width false 1) - width false 2) - width false 19) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 19) (((10 - cost 1) - cost 2) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk774 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [20]) 10 20 (((35 - width false 1) - width false 2) - width false 20) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 20) (((10 - cost 1) - cost 2) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk775 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [21]) 10 21 (((35 - width false 1) - width false 2) - width false 21) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 21) (((10 - cost 1) - cost 2) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk776 : checkFrom false ((([] ++ [1]) ++ [2]) ++ [22]) 10 22 (((35 - width false 1) - width false 2) - width false 22) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 22) (((10 - cost 1) - cost 2) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk755 : checkFrom false (([] ++ [1]) ++ [2]) 11 2 ((35 - width false 1) - width false 2) ((7 - isAnchor 1) - isAnchor 2) ((10 - cost 1) - cost 2) = true :=
  checkFrom_split false (([] ++ [1]) ++ [2]) 10 2 ((35 - width false 1) - width false 2) ((7 - isAnchor 1) - isAnchor 2) ((10 - cost 1) - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk756
      · exact chk757
      · exact chk758
      · exact chk759
      · exact chk760
      · exact chk761
      · exact chk762
      · exact chk763
      · exact chk764
      · exact chk765
      · exact chk766
      · exact chk767
      · exact chk768
      · exact chk769
      · exact chk770
      · exact chk771
      · exact chk772
      · exact chk773
      · exact chk774
      · exact chk775
      · exact chk776
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk779 : checkFrom false (((([] ++ [1]) ++ [3]) ++ [3]) ++ [3]) 9 3 ((((35 - width false 1) - width false 3) - width false 3) - width false 3) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 3) ((((10 - cost 1) - cost 3) - cost 3) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk781 : checkFrom false ((((([] ++ [1]) ++ [3]) ++ [3]) ++ [4]) ++ [4]) 8 4 (((((35 - width false 1) - width false 3) - width false 3) - width false 4) - width false 4) (((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 4) - isAnchor 4) (((((10 - cost 1) - cost 3) - cost 3) - cost 4) - cost 4) = true :=
  checkFrom_split false ((((([] ++ [1]) ++ [3]) ++ [3]) ++ [4]) ++ [4]) 7 4 (((((35 - width false 1) - width false 3) - width false 3) - width false 4) - width false 4) (((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 4) - isAnchor 4) (((((10 - cost 1) - cost 3) - cost 3) - cost 4) - cost 4) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk782 : checkFrom false ((((([] ++ [1]) ++ [3]) ++ [3]) ++ [4]) ++ [5]) 8 5 (((((35 - width false 1) - width false 3) - width false 3) - width false 4) - width false 5) (((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 4) - isAnchor 5) (((((10 - cost 1) - cost 3) - cost 3) - cost 4) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk783 : checkFrom false ((((([] ++ [1]) ++ [3]) ++ [3]) ++ [4]) ++ [8]) 8 8 (((((35 - width false 1) - width false 3) - width false 3) - width false 4) - width false 8) (((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 4) - isAnchor 8) (((((10 - cost 1) - cost 3) - cost 3) - cost 4) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk784 : checkFrom false ((((([] ++ [1]) ++ [3]) ++ [3]) ++ [4]) ++ [10]) 8 10 (((((35 - width false 1) - width false 3) - width false 3) - width false 4) - width false 10) (((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 4) - isAnchor 10) (((((10 - cost 1) - cost 3) - cost 3) - cost 4) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk785 : checkFrom false ((((([] ++ [1]) ++ [3]) ++ [3]) ++ [4]) ++ [11]) 8 11 (((((35 - width false 1) - width false 3) - width false 3) - width false 4) - width false 11) (((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 4) - isAnchor 11) (((((10 - cost 1) - cost 3) - cost 3) - cost 4) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk786 : checkFrom false ((((([] ++ [1]) ++ [3]) ++ [3]) ++ [4]) ++ [12]) 8 12 (((((35 - width false 1) - width false 3) - width false 3) - width false 4) - width false 12) (((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 4) - isAnchor 12) (((((10 - cost 1) - cost 3) - cost 3) - cost 4) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk787 : checkFrom false ((((([] ++ [1]) ++ [3]) ++ [3]) ++ [4]) ++ [15]) 8 15 (((((35 - width false 1) - width false 3) - width false 3) - width false 4) - width false 15) (((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 4) - isAnchor 15) (((((10 - cost 1) - cost 3) - cost 3) - cost 4) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk780 : checkFrom false (((([] ++ [1]) ++ [3]) ++ [3]) ++ [4]) 9 4 ((((35 - width false 1) - width false 3) - width false 3) - width false 4) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 4) ((((10 - cost 1) - cost 3) - cost 3) - cost 4) = true :=
  checkFrom_split false (((([] ++ [1]) ++ [3]) ++ [3]) ++ [4]) 8 4 ((((35 - width false 1) - width false 3) - width false 3) - width false 4) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 4) ((((10 - cost 1) - cost 3) - cost 3) - cost 4) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk781
      · exact chk782
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk783
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk784
      · exact chk785
      · exact chk786
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk787
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk788 : checkFrom false (((([] ++ [1]) ++ [3]) ++ [3]) ++ [5]) 9 5 ((((35 - width false 1) - width false 3) - width false 3) - width false 5) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 5) ((((10 - cost 1) - cost 3) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk789 : checkFrom false (((([] ++ [1]) ++ [3]) ++ [3]) ++ [6]) 9 6 ((((35 - width false 1) - width false 3) - width false 3) - width false 6) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 6) ((((10 - cost 1) - cost 3) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk790 : checkFrom false (((([] ++ [1]) ++ [3]) ++ [3]) ++ [7]) 9 7 ((((35 - width false 1) - width false 3) - width false 3) - width false 7) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 7) ((((10 - cost 1) - cost 3) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk791 : checkFrom false (((([] ++ [1]) ++ [3]) ++ [3]) ++ [8]) 9 8 ((((35 - width false 1) - width false 3) - width false 3) - width false 8) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 8) ((((10 - cost 1) - cost 3) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk792 : checkFrom false (((([] ++ [1]) ++ [3]) ++ [3]) ++ [10]) 9 10 ((((35 - width false 1) - width false 3) - width false 3) - width false 10) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 10) ((((10 - cost 1) - cost 3) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk793 : checkFrom false (((([] ++ [1]) ++ [3]) ++ [3]) ++ [11]) 9 11 ((((35 - width false 1) - width false 3) - width false 3) - width false 11) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 11) ((((10 - cost 1) - cost 3) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk794 : checkFrom false (((([] ++ [1]) ++ [3]) ++ [3]) ++ [12]) 9 12 ((((35 - width false 1) - width false 3) - width false 3) - width false 12) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 12) ((((10 - cost 1) - cost 3) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk795 : checkFrom false (((([] ++ [1]) ++ [3]) ++ [3]) ++ [13]) 9 13 ((((35 - width false 1) - width false 3) - width false 3) - width false 13) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 13) ((((10 - cost 1) - cost 3) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk796 : checkFrom false (((([] ++ [1]) ++ [3]) ++ [3]) ++ [15]) 9 15 ((((35 - width false 1) - width false 3) - width false 3) - width false 15) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 15) ((((10 - cost 1) - cost 3) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk797 : checkFrom false (((([] ++ [1]) ++ [3]) ++ [3]) ++ [16]) 9 16 ((((35 - width false 1) - width false 3) - width false 3) - width false 16) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 16) ((((10 - cost 1) - cost 3) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk798 : checkFrom false (((([] ++ [1]) ++ [3]) ++ [3]) ++ [17]) 9 17 ((((35 - width false 1) - width false 3) - width false 3) - width false 17) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 17) ((((10 - cost 1) - cost 3) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk799 : checkFrom false (((([] ++ [1]) ++ [3]) ++ [3]) ++ [19]) 9 19 ((((35 - width false 1) - width false 3) - width false 3) - width false 19) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 19) ((((10 - cost 1) - cost 3) - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk800 : checkFrom false (((([] ++ [1]) ++ [3]) ++ [3]) ++ [20]) 9 20 ((((35 - width false 1) - width false 3) - width false 3) - width false 20) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 20) ((((10 - cost 1) - cost 3) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk801 : checkFrom false (((([] ++ [1]) ++ [3]) ++ [3]) ++ [21]) 9 21 ((((35 - width false 1) - width false 3) - width false 3) - width false 21) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 21) ((((10 - cost 1) - cost 3) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk778 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [3]) 10 3 (((35 - width false 1) - width false 3) - width false 3) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) (((10 - cost 1) - cost 3) - cost 3) = true :=
  checkFrom_split false ((([] ++ [1]) ++ [3]) ++ [3]) 9 3 (((35 - width false 1) - width false 3) - width false 3) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) (((10 - cost 1) - cost 3) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk779
      · exact chk780
      · exact chk788
      · exact chk789
      · exact chk790
      · exact chk791
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk792
      · exact chk793
      · exact chk794
      · exact chk795
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk796
      · exact chk797
      · exact chk798
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk799
      · exact chk800
      · exact chk801
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk802 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [4]) 10 4 (((35 - width false 1) - width false 3) - width false 4) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 4) (((10 - cost 1) - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk803 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [5]) 10 5 (((35 - width false 1) - width false 3) - width false 5) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 5) (((10 - cost 1) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk804 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [6]) 10 6 (((35 - width false 1) - width false 3) - width false 6) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 6) (((10 - cost 1) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk805 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [7]) 10 7 (((35 - width false 1) - width false 3) - width false 7) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 7) (((10 - cost 1) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk806 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [8]) 10 8 (((35 - width false 1) - width false 3) - width false 8) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 8) (((10 - cost 1) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk807 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [9]) 10 9 (((35 - width false 1) - width false 3) - width false 9) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 9) (((10 - cost 1) - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk808 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [10]) 10 10 (((35 - width false 1) - width false 3) - width false 10) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 10) (((10 - cost 1) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk809 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [11]) 10 11 (((35 - width false 1) - width false 3) - width false 11) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 11) (((10 - cost 1) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk810 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [12]) 10 12 (((35 - width false 1) - width false 3) - width false 12) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 12) (((10 - cost 1) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk811 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [13]) 10 13 (((35 - width false 1) - width false 3) - width false 13) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 13) (((10 - cost 1) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk812 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [14]) 10 14 (((35 - width false 1) - width false 3) - width false 14) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 14) (((10 - cost 1) - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk813 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [15]) 10 15 (((35 - width false 1) - width false 3) - width false 15) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 15) (((10 - cost 1) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk814 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [16]) 10 16 (((35 - width false 1) - width false 3) - width false 16) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 16) (((10 - cost 1) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk815 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [17]) 10 17 (((35 - width false 1) - width false 3) - width false 17) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 17) (((10 - cost 1) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk816 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [18]) 10 18 (((35 - width false 1) - width false 3) - width false 18) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 18) (((10 - cost 1) - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk817 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [19]) 10 19 (((35 - width false 1) - width false 3) - width false 19) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 19) (((10 - cost 1) - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk818 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [20]) 10 20 (((35 - width false 1) - width false 3) - width false 20) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 20) (((10 - cost 1) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk819 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [21]) 10 21 (((35 - width false 1) - width false 3) - width false 21) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 21) (((10 - cost 1) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk820 : checkFrom false ((([] ++ [1]) ++ [3]) ++ [22]) 10 22 (((35 - width false 1) - width false 3) - width false 22) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 22) (((10 - cost 1) - cost 3) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk777 : checkFrom false (([] ++ [1]) ++ [3]) 11 3 ((35 - width false 1) - width false 3) ((7 - isAnchor 1) - isAnchor 3) ((10 - cost 1) - cost 3) = true :=
  checkFrom_split false (([] ++ [1]) ++ [3]) 10 3 ((35 - width false 1) - width false 3) ((7 - isAnchor 1) - isAnchor 3) ((10 - cost 1) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk778
      · exact chk802
      · exact chk803
      · exact chk804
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
      · exact chk818
      · exact chk819
      · exact chk820
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk821 : checkFrom false (([] ++ [1]) ++ [4]) 11 4 ((35 - width false 1) - width false 4) ((7 - isAnchor 1) - isAnchor 4) ((10 - cost 1) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk822 : checkFrom false (([] ++ [1]) ++ [5]) 11 5 ((35 - width false 1) - width false 5) ((7 - isAnchor 1) - isAnchor 5) ((10 - cost 1) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk823 : checkFrom false (([] ++ [1]) ++ [6]) 11 6 ((35 - width false 1) - width false 6) ((7 - isAnchor 1) - isAnchor 6) ((10 - cost 1) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk824 : checkFrom false (([] ++ [1]) ++ [7]) 11 7 ((35 - width false 1) - width false 7) ((7 - isAnchor 1) - isAnchor 7) ((10 - cost 1) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk825 : checkFrom false (([] ++ [1]) ++ [8]) 11 8 ((35 - width false 1) - width false 8) ((7 - isAnchor 1) - isAnchor 8) ((10 - cost 1) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk826 : checkFrom false (([] ++ [1]) ++ [9]) 11 9 ((35 - width false 1) - width false 9) ((7 - isAnchor 1) - isAnchor 9) ((10 - cost 1) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk827 : checkFrom false (([] ++ [1]) ++ [10]) 11 10 ((35 - width false 1) - width false 10) ((7 - isAnchor 1) - isAnchor 10) ((10 - cost 1) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk828 : checkFrom false (([] ++ [1]) ++ [11]) 11 11 ((35 - width false 1) - width false 11) ((7 - isAnchor 1) - isAnchor 11) ((10 - cost 1) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk829 : checkFrom false (([] ++ [1]) ++ [12]) 11 12 ((35 - width false 1) - width false 12) ((7 - isAnchor 1) - isAnchor 12) ((10 - cost 1) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk830 : checkFrom false (([] ++ [1]) ++ [13]) 11 13 ((35 - width false 1) - width false 13) ((7 - isAnchor 1) - isAnchor 13) ((10 - cost 1) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk831 : checkFrom false (([] ++ [1]) ++ [14]) 11 14 ((35 - width false 1) - width false 14) ((7 - isAnchor 1) - isAnchor 14) ((10 - cost 1) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk832 : checkFrom false (([] ++ [1]) ++ [15]) 11 15 ((35 - width false 1) - width false 15) ((7 - isAnchor 1) - isAnchor 15) ((10 - cost 1) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk833 : checkFrom false (([] ++ [1]) ++ [16]) 11 16 ((35 - width false 1) - width false 16) ((7 - isAnchor 1) - isAnchor 16) ((10 - cost 1) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk834 : checkFrom false (([] ++ [1]) ++ [17]) 11 17 ((35 - width false 1) - width false 17) ((7 - isAnchor 1) - isAnchor 17) ((10 - cost 1) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk835 : checkFrom false (([] ++ [1]) ++ [18]) 11 18 ((35 - width false 1) - width false 18) ((7 - isAnchor 1) - isAnchor 18) ((10 - cost 1) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk836 : checkFrom false (([] ++ [1]) ++ [19]) 11 19 ((35 - width false 1) - width false 19) ((7 - isAnchor 1) - isAnchor 19) ((10 - cost 1) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk837 : checkFrom false (([] ++ [1]) ++ [20]) 11 20 ((35 - width false 1) - width false 20) ((7 - isAnchor 1) - isAnchor 20) ((10 - cost 1) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk838 : checkFrom false (([] ++ [1]) ++ [21]) 11 21 ((35 - width false 1) - width false 21) ((7 - isAnchor 1) - isAnchor 21) ((10 - cost 1) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk839 : checkFrom false (([] ++ [1]) ++ [22]) 11 22 ((35 - width false 1) - width false 22) ((7 - isAnchor 1) - isAnchor 22) ((10 - cost 1) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk721 : checkFrom false ([] ++ [1]) 12 1 (35 - width false 1) (7 - isAnchor 1) (10 - cost 1) = true :=
  checkFrom_split false ([] ++ [1]) 11 1 (35 - width false 1) (7 - isAnchor 1) (10 - cost 1) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk722
      · exact chk755
      · exact chk777
      · exact chk821
      · exact chk822
      · exact chk823
      · exact chk824
      · exact chk825
      · exact chk826
      · exact chk827
      · exact chk828
      · exact chk829
      · exact chk830
      · exact chk831
      · exact chk832
      · exact chk833
      · exact chk834
      · exact chk835
      · exact chk836
      · exact chk837
      · exact chk838
      · exact chk839
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk843 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [2]) 9 2 ((((35 - width false 2) - width false 2) - width false 2) - width false 2) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 2) ((((10 - cost 2) - cost 2) - cost 2) - cost 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk844 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [3]) 9 3 ((((35 - width false 2) - width false 2) - width false 2) - width false 3) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) ((((10 - cost 2) - cost 2) - cost 2) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk845 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [4]) 9 4 ((((35 - width false 2) - width false 2) - width false 2) - width false 4) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 4) ((((10 - cost 2) - cost 2) - cost 2) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk846 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [5]) 9 5 ((((35 - width false 2) - width false 2) - width false 2) - width false 5) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 5) ((((10 - cost 2) - cost 2) - cost 2) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk847 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [6]) 9 6 ((((35 - width false 2) - width false 2) - width false 2) - width false 6) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 6) ((((10 - cost 2) - cost 2) - cost 2) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk848 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [7]) 9 7 ((((35 - width false 2) - width false 2) - width false 2) - width false 7) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 7) ((((10 - cost 2) - cost 2) - cost 2) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk849 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [8]) 9 8 ((((35 - width false 2) - width false 2) - width false 2) - width false 8) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 8) ((((10 - cost 2) - cost 2) - cost 2) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk850 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [9]) 9 9 ((((35 - width false 2) - width false 2) - width false 2) - width false 9) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 9) ((((10 - cost 2) - cost 2) - cost 2) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk851 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [10]) 9 10 ((((35 - width false 2) - width false 2) - width false 2) - width false 10) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 10) ((((10 - cost 2) - cost 2) - cost 2) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk852 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [11]) 9 11 ((((35 - width false 2) - width false 2) - width false 2) - width false 11) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 11) ((((10 - cost 2) - cost 2) - cost 2) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk853 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [12]) 9 12 ((((35 - width false 2) - width false 2) - width false 2) - width false 12) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 12) ((((10 - cost 2) - cost 2) - cost 2) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk854 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [13]) 9 13 ((((35 - width false 2) - width false 2) - width false 2) - width false 13) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 13) ((((10 - cost 2) - cost 2) - cost 2) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk855 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [14]) 9 14 ((((35 - width false 2) - width false 2) - width false 2) - width false 14) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 14) ((((10 - cost 2) - cost 2) - cost 2) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk856 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [15]) 9 15 ((((35 - width false 2) - width false 2) - width false 2) - width false 15) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 15) ((((10 - cost 2) - cost 2) - cost 2) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk857 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [16]) 9 16 ((((35 - width false 2) - width false 2) - width false 2) - width false 16) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 16) ((((10 - cost 2) - cost 2) - cost 2) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk858 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [17]) 9 17 ((((35 - width false 2) - width false 2) - width false 2) - width false 17) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 17) ((((10 - cost 2) - cost 2) - cost 2) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk859 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [18]) 9 18 ((((35 - width false 2) - width false 2) - width false 2) - width false 18) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 18) ((((10 - cost 2) - cost 2) - cost 2) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk860 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [19]) 9 19 ((((35 - width false 2) - width false 2) - width false 2) - width false 19) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 19) ((((10 - cost 2) - cost 2) - cost 2) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk861 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [20]) 9 20 ((((35 - width false 2) - width false 2) - width false 2) - width false 20) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 20) ((((10 - cost 2) - cost 2) - cost 2) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk862 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [21]) 9 21 ((((35 - width false 2) - width false 2) - width false 2) - width false 21) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 21) ((((10 - cost 2) - cost 2) - cost 2) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk863 : checkFrom false (((([] ++ [2]) ++ [2]) ++ [2]) ++ [22]) 9 22 ((((35 - width false 2) - width false 2) - width false 2) - width false 22) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 22) ((((10 - cost 2) - cost 2) - cost 2) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk842 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [2]) 10 2 (((35 - width false 2) - width false 2) - width false 2) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) (((10 - cost 2) - cost 2) - cost 2) = true :=
  checkFrom_split false ((([] ++ [2]) ++ [2]) ++ [2]) 9 2 (((35 - width false 2) - width false 2) - width false 2) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) (((10 - cost 2) - cost 2) - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk843
      · exact chk844
      · exact chk845
      · exact chk846
      · exact chk847
      · exact chk848
      · exact chk849
      · exact chk850
      · exact chk851
      · exact chk852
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
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk864 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [3]) 10 3 (((35 - width false 2) - width false 2) - width false 3) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) (((10 - cost 2) - cost 2) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk865 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [4]) 10 4 (((35 - width false 2) - width false 2) - width false 4) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 4) (((10 - cost 2) - cost 2) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk866 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [5]) 10 5 (((35 - width false 2) - width false 2) - width false 5) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 5) (((10 - cost 2) - cost 2) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk867 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [6]) 10 6 (((35 - width false 2) - width false 2) - width false 6) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 6) (((10 - cost 2) - cost 2) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk868 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [7]) 10 7 (((35 - width false 2) - width false 2) - width false 7) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 7) (((10 - cost 2) - cost 2) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk869 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [8]) 10 8 (((35 - width false 2) - width false 2) - width false 8) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 8) (((10 - cost 2) - cost 2) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk870 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [9]) 10 9 (((35 - width false 2) - width false 2) - width false 9) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 9) (((10 - cost 2) - cost 2) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk871 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [10]) 10 10 (((35 - width false 2) - width false 2) - width false 10) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 10) (((10 - cost 2) - cost 2) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk872 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [11]) 10 11 (((35 - width false 2) - width false 2) - width false 11) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 11) (((10 - cost 2) - cost 2) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk873 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [12]) 10 12 (((35 - width false 2) - width false 2) - width false 12) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 12) (((10 - cost 2) - cost 2) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk874 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [13]) 10 13 (((35 - width false 2) - width false 2) - width false 13) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 13) (((10 - cost 2) - cost 2) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk875 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [14]) 10 14 (((35 - width false 2) - width false 2) - width false 14) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 14) (((10 - cost 2) - cost 2) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk876 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [15]) 10 15 (((35 - width false 2) - width false 2) - width false 15) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 15) (((10 - cost 2) - cost 2) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk877 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [16]) 10 16 (((35 - width false 2) - width false 2) - width false 16) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 16) (((10 - cost 2) - cost 2) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk878 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [17]) 10 17 (((35 - width false 2) - width false 2) - width false 17) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 17) (((10 - cost 2) - cost 2) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk879 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [18]) 10 18 (((35 - width false 2) - width false 2) - width false 18) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 18) (((10 - cost 2) - cost 2) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk880 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [19]) 10 19 (((35 - width false 2) - width false 2) - width false 19) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 19) (((10 - cost 2) - cost 2) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk881 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [20]) 10 20 (((35 - width false 2) - width false 2) - width false 20) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 20) (((10 - cost 2) - cost 2) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk882 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [21]) 10 21 (((35 - width false 2) - width false 2) - width false 21) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 21) (((10 - cost 2) - cost 2) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk883 : checkFrom false ((([] ++ [2]) ++ [2]) ++ [22]) 10 22 (((35 - width false 2) - width false 2) - width false 22) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 22) (((10 - cost 2) - cost 2) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk841 : checkFrom false (([] ++ [2]) ++ [2]) 11 2 ((35 - width false 2) - width false 2) ((7 - isAnchor 2) - isAnchor 2) ((10 - cost 2) - cost 2) = true :=
  checkFrom_split false (([] ++ [2]) ++ [2]) 10 2 ((35 - width false 2) - width false 2) ((7 - isAnchor 2) - isAnchor 2) ((10 - cost 2) - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk842
      · exact chk864
      · exact chk865
      · exact chk866
      · exact chk867
      · exact chk868
      · exact chk869
      · exact chk870
      · exact chk871
      · exact chk872
      · exact chk873
      · exact chk874
      · exact chk875
      · exact chk876
      · exact chk877
      · exact chk878
      · exact chk879
      · exact chk880
      · exact chk881
      · exact chk882
      · exact chk883
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk887 : checkFrom false ((((([] ++ [2]) ++ [3]) ++ [3]) ++ [3]) ++ [3]) 8 3 (((((35 - width false 2) - width false 3) - width false 3) - width false 3) - width false 3) (((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 3) (((((10 - cost 2) - cost 3) - cost 3) - cost 3) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk888 : checkFrom false ((((([] ++ [2]) ++ [3]) ++ [3]) ++ [3]) ++ [4]) 8 4 (((((35 - width false 2) - width false 3) - width false 3) - width false 3) - width false 4) (((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 4) (((((10 - cost 2) - cost 3) - cost 3) - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk889 : checkFrom false ((((([] ++ [2]) ++ [3]) ++ [3]) ++ [3]) ++ [5]) 8 5 (((((35 - width false 2) - width false 3) - width false 3) - width false 3) - width false 5) (((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 5) (((((10 - cost 2) - cost 3) - cost 3) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk890 : checkFrom false ((((([] ++ [2]) ++ [3]) ++ [3]) ++ [3]) ++ [6]) 8 6 (((((35 - width false 2) - width false 3) - width false 3) - width false 3) - width false 6) (((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 6) (((((10 - cost 2) - cost 3) - cost 3) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk891 : checkFrom false ((((([] ++ [2]) ++ [3]) ++ [3]) ++ [3]) ++ [8]) 8 8 (((((35 - width false 2) - width false 3) - width false 3) - width false 3) - width false 8) (((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 8) (((((10 - cost 2) - cost 3) - cost 3) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk892 : checkFrom false ((((([] ++ [2]) ++ [3]) ++ [3]) ++ [3]) ++ [10]) 8 10 (((((35 - width false 2) - width false 3) - width false 3) - width false 3) - width false 10) (((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 10) (((((10 - cost 2) - cost 3) - cost 3) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk893 : checkFrom false ((((([] ++ [2]) ++ [3]) ++ [3]) ++ [3]) ++ [11]) 8 11 (((((35 - width false 2) - width false 3) - width false 3) - width false 3) - width false 11) (((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 11) (((((10 - cost 2) - cost 3) - cost 3) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk894 : checkFrom false ((((([] ++ [2]) ++ [3]) ++ [3]) ++ [3]) ++ [12]) 8 12 (((((35 - width false 2) - width false 3) - width false 3) - width false 3) - width false 12) (((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 12) (((((10 - cost 2) - cost 3) - cost 3) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk895 : checkFrom false ((((([] ++ [2]) ++ [3]) ++ [3]) ++ [3]) ++ [15]) 8 15 (((((35 - width false 2) - width false 3) - width false 3) - width false 3) - width false 15) (((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 15) (((((10 - cost 2) - cost 3) - cost 3) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk896 : checkFrom false ((((([] ++ [2]) ++ [3]) ++ [3]) ++ [3]) ++ [16]) 8 16 (((((35 - width false 2) - width false 3) - width false 3) - width false 3) - width false 16) (((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 16) (((((10 - cost 2) - cost 3) - cost 3) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk897 : checkFrom false ((((([] ++ [2]) ++ [3]) ++ [3]) ++ [3]) ++ [17]) 8 17 (((((35 - width false 2) - width false 3) - width false 3) - width false 3) - width false 17) (((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 17) (((((10 - cost 2) - cost 3) - cost 3) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk898 : checkFrom false ((((([] ++ [2]) ++ [3]) ++ [3]) ++ [3]) ++ [19]) 8 19 (((((35 - width false 2) - width false 3) - width false 3) - width false 3) - width false 19) (((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 19) (((((10 - cost 2) - cost 3) - cost 3) - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk899 : checkFrom false ((((([] ++ [2]) ++ [3]) ++ [3]) ++ [3]) ++ [20]) 8 20 (((((35 - width false 2) - width false 3) - width false 3) - width false 3) - width false 20) (((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 20) (((((10 - cost 2) - cost 3) - cost 3) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk900 : checkFrom false ((((([] ++ [2]) ++ [3]) ++ [3]) ++ [3]) ++ [21]) 8 21 (((((35 - width false 2) - width false 3) - width false 3) - width false 3) - width false 21) (((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 21) (((((10 - cost 2) - cost 3) - cost 3) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk886 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [3]) 9 3 ((((35 - width false 2) - width false 3) - width false 3) - width false 3) ((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 3) ((((10 - cost 2) - cost 3) - cost 3) - cost 3) = true :=
  checkFrom_split false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [3]) 8 3 ((((35 - width false 2) - width false 3) - width false 3) - width false 3) ((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 3) ((((10 - cost 2) - cost 3) - cost 3) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk887
      · exact chk888
      · exact chk889
      · exact chk890
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk891
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk892
      · exact chk893
      · exact chk894
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk895
      · exact chk896
      · exact chk897
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk898
      · exact chk899
      · exact chk900
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk901 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [4]) 9 4 ((((35 - width false 2) - width false 3) - width false 3) - width false 4) ((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 4) ((((10 - cost 2) - cost 3) - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk902 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [5]) 9 5 ((((35 - width false 2) - width false 3) - width false 3) - width false 5) ((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 5) ((((10 - cost 2) - cost 3) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk903 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [6]) 9 6 ((((35 - width false 2) - width false 3) - width false 3) - width false 6) ((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 6) ((((10 - cost 2) - cost 3) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk904 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [7]) 9 7 ((((35 - width false 2) - width false 3) - width false 3) - width false 7) ((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 7) ((((10 - cost 2) - cost 3) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk905 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [8]) 9 8 ((((35 - width false 2) - width false 3) - width false 3) - width false 8) ((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 8) ((((10 - cost 2) - cost 3) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk906 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [9]) 9 9 ((((35 - width false 2) - width false 3) - width false 3) - width false 9) ((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 9) ((((10 - cost 2) - cost 3) - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk907 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [10]) 9 10 ((((35 - width false 2) - width false 3) - width false 3) - width false 10) ((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 10) ((((10 - cost 2) - cost 3) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk908 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [11]) 9 11 ((((35 - width false 2) - width false 3) - width false 3) - width false 11) ((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 11) ((((10 - cost 2) - cost 3) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk909 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [12]) 9 12 ((((35 - width false 2) - width false 3) - width false 3) - width false 12) ((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 12) ((((10 - cost 2) - cost 3) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk910 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [13]) 9 13 ((((35 - width false 2) - width false 3) - width false 3) - width false 13) ((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 13) ((((10 - cost 2) - cost 3) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk911 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [14]) 9 14 ((((35 - width false 2) - width false 3) - width false 3) - width false 14) ((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 14) ((((10 - cost 2) - cost 3) - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk912 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [15]) 9 15 ((((35 - width false 2) - width false 3) - width false 3) - width false 15) ((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 15) ((((10 - cost 2) - cost 3) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk913 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [16]) 9 16 ((((35 - width false 2) - width false 3) - width false 3) - width false 16) ((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 16) ((((10 - cost 2) - cost 3) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk914 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [17]) 9 17 ((((35 - width false 2) - width false 3) - width false 3) - width false 17) ((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 17) ((((10 - cost 2) - cost 3) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk915 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [18]) 9 18 ((((35 - width false 2) - width false 3) - width false 3) - width false 18) ((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 18) ((((10 - cost 2) - cost 3) - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk916 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [19]) 9 19 ((((35 - width false 2) - width false 3) - width false 3) - width false 19) ((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 19) ((((10 - cost 2) - cost 3) - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk917 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [20]) 9 20 ((((35 - width false 2) - width false 3) - width false 3) - width false 20) ((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 20) ((((10 - cost 2) - cost 3) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk918 : checkFrom false (((([] ++ [2]) ++ [3]) ++ [3]) ++ [21]) 9 21 ((((35 - width false 2) - width false 3) - width false 3) - width false 21) ((((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 21) ((((10 - cost 2) - cost 3) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk885 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [3]) 10 3 (((35 - width false 2) - width false 3) - width false 3) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) (((10 - cost 2) - cost 3) - cost 3) = true :=
  checkFrom_split false ((([] ++ [2]) ++ [3]) ++ [3]) 9 3 (((35 - width false 2) - width false 3) - width false 3) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) (((10 - cost 2) - cost 3) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk886
      · exact chk901
      · exact chk902
      · exact chk903
      · exact chk904
      · exact chk905
      · exact chk906
      · exact chk907
      · exact chk908
      · exact chk909
      · exact chk910
      · exact chk911
      · exact chk912
      · exact chk913
      · exact chk914
      · exact chk915
      · exact chk916
      · exact chk917
      · exact chk918
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk919 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [4]) 10 4 (((35 - width false 2) - width false 3) - width false 4) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 4) (((10 - cost 2) - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk920 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [5]) 10 5 (((35 - width false 2) - width false 3) - width false 5) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 5) (((10 - cost 2) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk921 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [6]) 10 6 (((35 - width false 2) - width false 3) - width false 6) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 6) (((10 - cost 2) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk922 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [7]) 10 7 (((35 - width false 2) - width false 3) - width false 7) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 7) (((10 - cost 2) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk923 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [8]) 10 8 (((35 - width false 2) - width false 3) - width false 8) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 8) (((10 - cost 2) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk924 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [9]) 10 9 (((35 - width false 2) - width false 3) - width false 9) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 9) (((10 - cost 2) - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk925 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [10]) 10 10 (((35 - width false 2) - width false 3) - width false 10) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 10) (((10 - cost 2) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk926 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [11]) 10 11 (((35 - width false 2) - width false 3) - width false 11) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 11) (((10 - cost 2) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk927 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [12]) 10 12 (((35 - width false 2) - width false 3) - width false 12) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 12) (((10 - cost 2) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk928 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [13]) 10 13 (((35 - width false 2) - width false 3) - width false 13) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 13) (((10 - cost 2) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk929 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [14]) 10 14 (((35 - width false 2) - width false 3) - width false 14) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 14) (((10 - cost 2) - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk930 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [15]) 10 15 (((35 - width false 2) - width false 3) - width false 15) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 15) (((10 - cost 2) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk931 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [16]) 10 16 (((35 - width false 2) - width false 3) - width false 16) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 16) (((10 - cost 2) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk932 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [17]) 10 17 (((35 - width false 2) - width false 3) - width false 17) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 17) (((10 - cost 2) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk933 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [18]) 10 18 (((35 - width false 2) - width false 3) - width false 18) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 18) (((10 - cost 2) - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk934 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [19]) 10 19 (((35 - width false 2) - width false 3) - width false 19) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 19) (((10 - cost 2) - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk935 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [20]) 10 20 (((35 - width false 2) - width false 3) - width false 20) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 20) (((10 - cost 2) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk936 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [21]) 10 21 (((35 - width false 2) - width false 3) - width false 21) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 21) (((10 - cost 2) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk937 : checkFrom false ((([] ++ [2]) ++ [3]) ++ [22]) 10 22 (((35 - width false 2) - width false 3) - width false 22) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 22) (((10 - cost 2) - cost 3) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk884 : checkFrom false (([] ++ [2]) ++ [3]) 11 3 ((35 - width false 2) - width false 3) ((7 - isAnchor 2) - isAnchor 3) ((10 - cost 2) - cost 3) = true :=
  checkFrom_split false (([] ++ [2]) ++ [3]) 10 3 ((35 - width false 2) - width false 3) ((7 - isAnchor 2) - isAnchor 3) ((10 - cost 2) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk885
      · exact chk919
      · exact chk920
      · exact chk921
      · exact chk922
      · exact chk923
      · exact chk924
      · exact chk925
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
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk938 : checkFrom false (([] ++ [2]) ++ [4]) 11 4 ((35 - width false 2) - width false 4) ((7 - isAnchor 2) - isAnchor 4) ((10 - cost 2) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk939 : checkFrom false (([] ++ [2]) ++ [5]) 11 5 ((35 - width false 2) - width false 5) ((7 - isAnchor 2) - isAnchor 5) ((10 - cost 2) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk940 : checkFrom false (([] ++ [2]) ++ [6]) 11 6 ((35 - width false 2) - width false 6) ((7 - isAnchor 2) - isAnchor 6) ((10 - cost 2) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk941 : checkFrom false (([] ++ [2]) ++ [7]) 11 7 ((35 - width false 2) - width false 7) ((7 - isAnchor 2) - isAnchor 7) ((10 - cost 2) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk942 : checkFrom false (([] ++ [2]) ++ [8]) 11 8 ((35 - width false 2) - width false 8) ((7 - isAnchor 2) - isAnchor 8) ((10 - cost 2) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk943 : checkFrom false (([] ++ [2]) ++ [9]) 11 9 ((35 - width false 2) - width false 9) ((7 - isAnchor 2) - isAnchor 9) ((10 - cost 2) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk944 : checkFrom false (([] ++ [2]) ++ [10]) 11 10 ((35 - width false 2) - width false 10) ((7 - isAnchor 2) - isAnchor 10) ((10 - cost 2) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk945 : checkFrom false (([] ++ [2]) ++ [11]) 11 11 ((35 - width false 2) - width false 11) ((7 - isAnchor 2) - isAnchor 11) ((10 - cost 2) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk946 : checkFrom false (([] ++ [2]) ++ [12]) 11 12 ((35 - width false 2) - width false 12) ((7 - isAnchor 2) - isAnchor 12) ((10 - cost 2) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk947 : checkFrom false (([] ++ [2]) ++ [13]) 11 13 ((35 - width false 2) - width false 13) ((7 - isAnchor 2) - isAnchor 13) ((10 - cost 2) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk948 : checkFrom false (([] ++ [2]) ++ [14]) 11 14 ((35 - width false 2) - width false 14) ((7 - isAnchor 2) - isAnchor 14) ((10 - cost 2) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk949 : checkFrom false (([] ++ [2]) ++ [15]) 11 15 ((35 - width false 2) - width false 15) ((7 - isAnchor 2) - isAnchor 15) ((10 - cost 2) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk950 : checkFrom false (([] ++ [2]) ++ [16]) 11 16 ((35 - width false 2) - width false 16) ((7 - isAnchor 2) - isAnchor 16) ((10 - cost 2) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk951 : checkFrom false (([] ++ [2]) ++ [17]) 11 17 ((35 - width false 2) - width false 17) ((7 - isAnchor 2) - isAnchor 17) ((10 - cost 2) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk952 : checkFrom false (([] ++ [2]) ++ [18]) 11 18 ((35 - width false 2) - width false 18) ((7 - isAnchor 2) - isAnchor 18) ((10 - cost 2) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk953 : checkFrom false (([] ++ [2]) ++ [19]) 11 19 ((35 - width false 2) - width false 19) ((7 - isAnchor 2) - isAnchor 19) ((10 - cost 2) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk954 : checkFrom false (([] ++ [2]) ++ [20]) 11 20 ((35 - width false 2) - width false 20) ((7 - isAnchor 2) - isAnchor 20) ((10 - cost 2) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk955 : checkFrom false (([] ++ [2]) ++ [21]) 11 21 ((35 - width false 2) - width false 21) ((7 - isAnchor 2) - isAnchor 21) ((10 - cost 2) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk956 : checkFrom false (([] ++ [2]) ++ [22]) 11 22 ((35 - width false 2) - width false 22) ((7 - isAnchor 2) - isAnchor 22) ((10 - cost 2) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk840 : checkFrom false ([] ++ [2]) 12 2 (35 - width false 2) (7 - isAnchor 2) (10 - cost 2) = true :=
  checkFrom_split false ([] ++ [2]) 11 2 (35 - width false 2) (7 - isAnchor 2) (10 - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk841
      · exact chk884
      · exact chk938
      · exact chk939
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
      · exact chk953
      · exact chk954
      · exact chk955
      · exact chk956
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk960 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [3]) 9 3 ((((35 - width false 3) - width false 3) - width false 3) - width false 3) ((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 3) ((((10 - cost 3) - cost 3) - cost 3) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk962 : checkFrom false ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [4]) ++ [4]) 8 4 (((((35 - width false 3) - width false 3) - width false 3) - width false 4) - width false 4) (((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 4) - isAnchor 4) (((((10 - cost 3) - cost 3) - cost 3) - cost 4) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk963 : checkFrom false ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [4]) ++ [5]) 8 5 (((((35 - width false 3) - width false 3) - width false 3) - width false 4) - width false 5) (((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 4) - isAnchor 5) (((((10 - cost 3) - cost 3) - cost 3) - cost 4) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk964 : checkFrom false ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [4]) ++ [6]) 8 6 (((((35 - width false 3) - width false 3) - width false 3) - width false 4) - width false 6) (((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 4) - isAnchor 6) (((((10 - cost 3) - cost 3) - cost 3) - cost 4) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk965 : checkFrom false ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [4]) ++ [7]) 8 7 (((((35 - width false 3) - width false 3) - width false 3) - width false 4) - width false 7) (((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 4) - isAnchor 7) (((((10 - cost 3) - cost 3) - cost 3) - cost 4) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk966 : checkFrom false ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [4]) ++ [8]) 8 8 (((((35 - width false 3) - width false 3) - width false 3) - width false 4) - width false 8) (((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 4) - isAnchor 8) (((((10 - cost 3) - cost 3) - cost 3) - cost 4) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk967 : checkFrom false ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [4]) ++ [10]) 8 10 (((((35 - width false 3) - width false 3) - width false 3) - width false 4) - width false 10) (((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 4) - isAnchor 10) (((((10 - cost 3) - cost 3) - cost 3) - cost 4) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk968 : checkFrom false ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [4]) ++ [11]) 8 11 (((((35 - width false 3) - width false 3) - width false 3) - width false 4) - width false 11) (((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 4) - isAnchor 11) (((((10 - cost 3) - cost 3) - cost 3) - cost 4) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk969 : checkFrom false ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [4]) ++ [12]) 8 12 (((((35 - width false 3) - width false 3) - width false 3) - width false 4) - width false 12) (((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 4) - isAnchor 12) (((((10 - cost 3) - cost 3) - cost 3) - cost 4) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk970 : checkFrom false ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [4]) ++ [13]) 8 13 (((((35 - width false 3) - width false 3) - width false 3) - width false 4) - width false 13) (((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 4) - isAnchor 13) (((((10 - cost 3) - cost 3) - cost 3) - cost 4) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk971 : checkFrom false ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [4]) ++ [15]) 8 15 (((((35 - width false 3) - width false 3) - width false 3) - width false 4) - width false 15) (((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 4) - isAnchor 15) (((((10 - cost 3) - cost 3) - cost 3) - cost 4) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk972 : checkFrom false ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [4]) ++ [16]) 8 16 (((((35 - width false 3) - width false 3) - width false 3) - width false 4) - width false 16) (((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 4) - isAnchor 16) (((((10 - cost 3) - cost 3) - cost 3) - cost 4) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk961 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [4]) 9 4 ((((35 - width false 3) - width false 3) - width false 3) - width false 4) ((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 4) ((((10 - cost 3) - cost 3) - cost 3) - cost 4) = true :=
  checkFrom_split false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [4]) 8 4 ((((35 - width false 3) - width false 3) - width false 3) - width false 4) ((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 4) ((((10 - cost 3) - cost 3) - cost 3) - cost 4) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk962
      · exact chk963
      · exact chk964
      · exact chk965
      · exact chk966
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk967
      · exact chk968
      · exact chk969
      · exact chk970
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk971
      · exact chk972
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk974 : checkFrom false ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [5]) ++ [5]) 8 5 (((((35 - width false 3) - width false 3) - width false 3) - width false 5) - width false 5) (((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 5) - isAnchor 5) (((((10 - cost 3) - cost 3) - cost 3) - cost 5) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk975 : checkFrom false ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [5]) ++ [6]) 8 6 (((((35 - width false 3) - width false 3) - width false 3) - width false 5) - width false 6) (((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 5) - isAnchor 6) (((((10 - cost 3) - cost 3) - cost 3) - cost 5) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk976 : checkFrom false ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [5]) ++ [8]) 8 8 (((((35 - width false 3) - width false 3) - width false 3) - width false 5) - width false 8) (((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 5) - isAnchor 8) (((((10 - cost 3) - cost 3) - cost 3) - cost 5) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk977 : checkFrom false ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [5]) ++ [10]) 8 10 (((((35 - width false 3) - width false 3) - width false 3) - width false 5) - width false 10) (((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 5) - isAnchor 10) (((((10 - cost 3) - cost 3) - cost 3) - cost 5) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk978 : checkFrom false ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [5]) ++ [11]) 8 11 (((((35 - width false 3) - width false 3) - width false 3) - width false 5) - width false 11) (((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 5) - isAnchor 11) (((((10 - cost 3) - cost 3) - cost 3) - cost 5) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk979 : checkFrom false ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [5]) ++ [12]) 8 12 (((((35 - width false 3) - width false 3) - width false 3) - width false 5) - width false 12) (((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 5) - isAnchor 12) (((((10 - cost 3) - cost 3) - cost 3) - cost 5) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk980 : checkFrom false ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [5]) ++ [13]) 8 13 (((((35 - width false 3) - width false 3) - width false 3) - width false 5) - width false 13) (((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 5) - isAnchor 13) (((((10 - cost 3) - cost 3) - cost 3) - cost 5) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk981 : checkFrom false ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [5]) ++ [15]) 8 15 (((((35 - width false 3) - width false 3) - width false 3) - width false 5) - width false 15) (((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 5) - isAnchor 15) (((((10 - cost 3) - cost 3) - cost 3) - cost 5) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk982 : checkFrom false ((((([] ++ [3]) ++ [3]) ++ [3]) ++ [5]) ++ [16]) 8 16 (((((35 - width false 3) - width false 3) - width false 3) - width false 5) - width false 16) (((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 5) - isAnchor 16) (((((10 - cost 3) - cost 3) - cost 3) - cost 5) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk973 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [5]) 9 5 ((((35 - width false 3) - width false 3) - width false 3) - width false 5) ((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 5) ((((10 - cost 3) - cost 3) - cost 3) - cost 5) = true :=
  checkFrom_split false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [5]) 8 5 ((((35 - width false 3) - width false 3) - width false 3) - width false 5) ((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 5) ((((10 - cost 3) - cost 3) - cost 3) - cost 5) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk974
      · exact chk975
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk976
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk977
      · exact chk978
      · exact chk979
      · exact chk980
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk981
      · exact chk982
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk983 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [6]) 9 6 ((((35 - width false 3) - width false 3) - width false 3) - width false 6) ((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 6) ((((10 - cost 3) - cost 3) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk984 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [7]) 9 7 ((((35 - width false 3) - width false 3) - width false 3) - width false 7) ((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 7) ((((10 - cost 3) - cost 3) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk985 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [8]) 9 8 ((((35 - width false 3) - width false 3) - width false 3) - width false 8) ((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 8) ((((10 - cost 3) - cost 3) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk986 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [9]) 9 9 ((((35 - width false 3) - width false 3) - width false 3) - width false 9) ((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 9) ((((10 - cost 3) - cost 3) - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk987 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [10]) 9 10 ((((35 - width false 3) - width false 3) - width false 3) - width false 10) ((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 10) ((((10 - cost 3) - cost 3) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk988 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [11]) 9 11 ((((35 - width false 3) - width false 3) - width false 3) - width false 11) ((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 11) ((((10 - cost 3) - cost 3) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk989 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [12]) 9 12 ((((35 - width false 3) - width false 3) - width false 3) - width false 12) ((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 12) ((((10 - cost 3) - cost 3) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk990 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [13]) 9 13 ((((35 - width false 3) - width false 3) - width false 3) - width false 13) ((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 13) ((((10 - cost 3) - cost 3) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk991 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [14]) 9 14 ((((35 - width false 3) - width false 3) - width false 3) - width false 14) ((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 14) ((((10 - cost 3) - cost 3) - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk992 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [15]) 9 15 ((((35 - width false 3) - width false 3) - width false 3) - width false 15) ((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 15) ((((10 - cost 3) - cost 3) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk993 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [16]) 9 16 ((((35 - width false 3) - width false 3) - width false 3) - width false 16) ((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 16) ((((10 - cost 3) - cost 3) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk994 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [17]) 9 17 ((((35 - width false 3) - width false 3) - width false 3) - width false 17) ((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 17) ((((10 - cost 3) - cost 3) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk995 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [18]) 9 18 ((((35 - width false 3) - width false 3) - width false 3) - width false 18) ((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 18) ((((10 - cost 3) - cost 3) - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk996 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [19]) 9 19 ((((35 - width false 3) - width false 3) - width false 3) - width false 19) ((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 19) ((((10 - cost 3) - cost 3) - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk997 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [20]) 9 20 ((((35 - width false 3) - width false 3) - width false 3) - width false 20) ((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 20) ((((10 - cost 3) - cost 3) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk998 : checkFrom false (((([] ++ [3]) ++ [3]) ++ [3]) ++ [21]) 9 21 ((((35 - width false 3) - width false 3) - width false 3) - width false 21) ((((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) - isAnchor 21) ((((10 - cost 3) - cost 3) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk959 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [3]) 10 3 (((35 - width false 3) - width false 3) - width false 3) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) (((10 - cost 3) - cost 3) - cost 3) = true :=
  checkFrom_split false ((([] ++ [3]) ++ [3]) ++ [3]) 9 3 (((35 - width false 3) - width false 3) - width false 3) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) (((10 - cost 3) - cost 3) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk960
      · exact chk961
      · exact chk973
      · exact chk983
      · exact chk984
      · exact chk985
      · exact chk986
      · exact chk987
      · exact chk988
      · exact chk989
      · exact chk990
      · exact chk991
      · exact chk992
      · exact chk993
      · exact chk994
      · exact chk995
      · exact chk996
      · exact chk997
      · exact chk998
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk999 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [4]) 10 4 (((35 - width false 3) - width false 3) - width false 4) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 4) (((10 - cost 3) - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1000 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [5]) 10 5 (((35 - width false 3) - width false 3) - width false 5) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 5) (((10 - cost 3) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1001 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [6]) 10 6 (((35 - width false 3) - width false 3) - width false 6) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 6) (((10 - cost 3) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1002 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [7]) 10 7 (((35 - width false 3) - width false 3) - width false 7) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 7) (((10 - cost 3) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1003 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [8]) 10 8 (((35 - width false 3) - width false 3) - width false 8) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 8) (((10 - cost 3) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1004 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [9]) 10 9 (((35 - width false 3) - width false 3) - width false 9) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 9) (((10 - cost 3) - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1005 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [10]) 10 10 (((35 - width false 3) - width false 3) - width false 10) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 10) (((10 - cost 3) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1006 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [11]) 10 11 (((35 - width false 3) - width false 3) - width false 11) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 11) (((10 - cost 3) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1007 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [12]) 10 12 (((35 - width false 3) - width false 3) - width false 12) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 12) (((10 - cost 3) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1008 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [13]) 10 13 (((35 - width false 3) - width false 3) - width false 13) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 13) (((10 - cost 3) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1009 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [14]) 10 14 (((35 - width false 3) - width false 3) - width false 14) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 14) (((10 - cost 3) - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1010 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [15]) 10 15 (((35 - width false 3) - width false 3) - width false 15) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 15) (((10 - cost 3) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1011 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [16]) 10 16 (((35 - width false 3) - width false 3) - width false 16) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 16) (((10 - cost 3) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1012 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [17]) 10 17 (((35 - width false 3) - width false 3) - width false 17) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 17) (((10 - cost 3) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1013 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [18]) 10 18 (((35 - width false 3) - width false 3) - width false 18) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 18) (((10 - cost 3) - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1014 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [19]) 10 19 (((35 - width false 3) - width false 3) - width false 19) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 19) (((10 - cost 3) - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1015 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [20]) 10 20 (((35 - width false 3) - width false 3) - width false 20) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 20) (((10 - cost 3) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1016 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [21]) 10 21 (((35 - width false 3) - width false 3) - width false 21) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 21) (((10 - cost 3) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1017 : checkFrom false ((([] ++ [3]) ++ [3]) ++ [22]) 10 22 (((35 - width false 3) - width false 3) - width false 22) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 22) (((10 - cost 3) - cost 3) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk958 : checkFrom false (([] ++ [3]) ++ [3]) 11 3 ((35 - width false 3) - width false 3) ((7 - isAnchor 3) - isAnchor 3) ((10 - cost 3) - cost 3) = true :=
  checkFrom_split false (([] ++ [3]) ++ [3]) 10 3 ((35 - width false 3) - width false 3) ((7 - isAnchor 3) - isAnchor 3) ((10 - cost 3) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk959
      · exact chk999
      · exact chk1000
      · exact chk1001
      · exact chk1002
      · exact chk1003
      · exact chk1004
      · exact chk1005
      · exact chk1006
      · exact chk1007
      · exact chk1008
      · exact chk1009
      · exact chk1010
      · exact chk1011
      · exact chk1012
      · exact chk1013
      · exact chk1014
      · exact chk1015
      · exact chk1016
      · exact chk1017
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1018 : checkFrom false (([] ++ [3]) ++ [4]) 11 4 ((35 - width false 3) - width false 4) ((7 - isAnchor 3) - isAnchor 4) ((10 - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1019 : checkFrom false (([] ++ [3]) ++ [5]) 11 5 ((35 - width false 3) - width false 5) ((7 - isAnchor 3) - isAnchor 5) ((10 - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1020 : checkFrom false (([] ++ [3]) ++ [6]) 11 6 ((35 - width false 3) - width false 6) ((7 - isAnchor 3) - isAnchor 6) ((10 - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1021 : checkFrom false (([] ++ [3]) ++ [7]) 11 7 ((35 - width false 3) - width false 7) ((7 - isAnchor 3) - isAnchor 7) ((10 - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1022 : checkFrom false (([] ++ [3]) ++ [8]) 11 8 ((35 - width false 3) - width false 8) ((7 - isAnchor 3) - isAnchor 8) ((10 - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1023 : checkFrom false (([] ++ [3]) ++ [9]) 11 9 ((35 - width false 3) - width false 9) ((7 - isAnchor 3) - isAnchor 9) ((10 - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1024 : checkFrom false (([] ++ [3]) ++ [10]) 11 10 ((35 - width false 3) - width false 10) ((7 - isAnchor 3) - isAnchor 10) ((10 - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1025 : checkFrom false (([] ++ [3]) ++ [11]) 11 11 ((35 - width false 3) - width false 11) ((7 - isAnchor 3) - isAnchor 11) ((10 - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1026 : checkFrom false (([] ++ [3]) ++ [12]) 11 12 ((35 - width false 3) - width false 12) ((7 - isAnchor 3) - isAnchor 12) ((10 - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1027 : checkFrom false (([] ++ [3]) ++ [13]) 11 13 ((35 - width false 3) - width false 13) ((7 - isAnchor 3) - isAnchor 13) ((10 - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1028 : checkFrom false (([] ++ [3]) ++ [14]) 11 14 ((35 - width false 3) - width false 14) ((7 - isAnchor 3) - isAnchor 14) ((10 - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1029 : checkFrom false (([] ++ [3]) ++ [15]) 11 15 ((35 - width false 3) - width false 15) ((7 - isAnchor 3) - isAnchor 15) ((10 - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1030 : checkFrom false (([] ++ [3]) ++ [16]) 11 16 ((35 - width false 3) - width false 16) ((7 - isAnchor 3) - isAnchor 16) ((10 - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1031 : checkFrom false (([] ++ [3]) ++ [17]) 11 17 ((35 - width false 3) - width false 17) ((7 - isAnchor 3) - isAnchor 17) ((10 - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1032 : checkFrom false (([] ++ [3]) ++ [18]) 11 18 ((35 - width false 3) - width false 18) ((7 - isAnchor 3) - isAnchor 18) ((10 - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1033 : checkFrom false (([] ++ [3]) ++ [19]) 11 19 ((35 - width false 3) - width false 19) ((7 - isAnchor 3) - isAnchor 19) ((10 - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1034 : checkFrom false (([] ++ [3]) ++ [20]) 11 20 ((35 - width false 3) - width false 20) ((7 - isAnchor 3) - isAnchor 20) ((10 - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1035 : checkFrom false (([] ++ [3]) ++ [21]) 11 21 ((35 - width false 3) - width false 21) ((7 - isAnchor 3) - isAnchor 21) ((10 - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1036 : checkFrom false (([] ++ [3]) ++ [22]) 11 22 ((35 - width false 3) - width false 22) ((7 - isAnchor 3) - isAnchor 22) ((10 - cost 3) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk957 : checkFrom false ([] ++ [3]) 12 3 (35 - width false 3) (7 - isAnchor 3) (10 - cost 3) = true :=
  checkFrom_split false ([] ++ [3]) 11 3 (35 - width false 3) (7 - isAnchor 3) (10 - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk958
      · exact chk1018
      · exact chk1019
      · exact chk1020
      · exact chk1021
      · exact chk1022
      · exact chk1023
      · exact chk1024
      · exact chk1025
      · exact chk1026
      · exact chk1027
      · exact chk1028
      · exact chk1029
      · exact chk1030
      · exact chk1031
      · exact chk1032
      · exact chk1033
      · exact chk1034
      · exact chk1035
      · exact chk1036
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1037 : checkFrom false ([] ++ [4]) 12 4 (35 - width false 4) (7 - isAnchor 4) (10 - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1038 : checkFrom false ([] ++ [5]) 12 5 (35 - width false 5) (7 - isAnchor 5) (10 - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1039 : checkFrom false ([] ++ [6]) 12 6 (35 - width false 6) (7 - isAnchor 6) (10 - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1040 : checkFrom false ([] ++ [7]) 12 7 (35 - width false 7) (7 - isAnchor 7) (10 - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1041 : checkFrom false ([] ++ [8]) 12 8 (35 - width false 8) (7 - isAnchor 8) (10 - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1042 : checkFrom false ([] ++ [9]) 12 9 (35 - width false 9) (7 - isAnchor 9) (10 - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1043 : checkFrom false ([] ++ [10]) 12 10 (35 - width false 10) (7 - isAnchor 10) (10 - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1044 : checkFrom false ([] ++ [11]) 12 11 (35 - width false 11) (7 - isAnchor 11) (10 - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1045 : checkFrom false ([] ++ [12]) 12 12 (35 - width false 12) (7 - isAnchor 12) (10 - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1046 : checkFrom false ([] ++ [13]) 12 13 (35 - width false 13) (7 - isAnchor 13) (10 - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1047 : checkFrom false ([] ++ [14]) 12 14 (35 - width false 14) (7 - isAnchor 14) (10 - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1048 : checkFrom false ([] ++ [15]) 12 15 (35 - width false 15) (7 - isAnchor 15) (10 - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1049 : checkFrom false ([] ++ [16]) 12 16 (35 - width false 16) (7 - isAnchor 16) (10 - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1050 : checkFrom false ([] ++ [17]) 12 17 (35 - width false 17) (7 - isAnchor 17) (10 - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1051 : checkFrom false ([] ++ [18]) 12 18 (35 - width false 18) (7 - isAnchor 18) (10 - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1052 : checkFrom false ([] ++ [19]) 12 19 (35 - width false 19) (7 - isAnchor 19) (10 - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1053 : checkFrom false ([] ++ [20]) 12 20 (35 - width false 20) (7 - isAnchor 20) (10 - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1054 : checkFrom false ([] ++ [21]) 12 21 (35 - width false 21) (7 - isAnchor 21) (10 - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1055 : checkFrom false ([] ++ [22]) 12 22 (35 - width false 22) (7 - isAnchor 22) (10 - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1 : checkFrom false [] 13 0 35 7 10 = true :=
  checkFrom_split false [] 12 0 35 7 10 (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk2
      · exact chk721
      · exact chk840
      · exact chk957
      · exact chk1037
      · exact chk1038
      · exact chk1039
      · exact chk1040
      · exact chk1041
      · exact chk1042
      · exact chk1043
      · exact chk1044
      · exact chk1045
      · exact chk1046
      · exact chk1047
      · exact chk1048
      · exact chk1049
      · exact chk1050
      · exact chk1051
      · exact chk1052
      · exact chk1053
      · exact chk1054
      · exact chk1055
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1059 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [0]) 10 0 (((35 - width true 0) - width true 0) - width true 0) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 0) (((10 - cost 0) - cost 0) - cost 0) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1060 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [1]) 10 1 (((35 - width true 0) - width true 0) - width true 1) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 1) (((10 - cost 0) - cost 0) - cost 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1062 : checkFrom true (((([] ++ [0]) ++ [0]) ++ [2]) ++ [3]) 9 3 ((((35 - width true 0) - width true 0) - width true 2) - width true 3) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 3) ((((10 - cost 0) - cost 0) - cost 2) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1063 : checkFrom true (((([] ++ [0]) ++ [0]) ++ [2]) ++ [6]) 9 6 ((((35 - width true 0) - width true 0) - width true 2) - width true 6) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 6) ((((10 - cost 0) - cost 0) - cost 2) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1064 : checkFrom true (((([] ++ [0]) ++ [0]) ++ [2]) ++ [7]) 9 7 ((((35 - width true 0) - width true 0) - width true 2) - width true 7) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 7) ((((10 - cost 0) - cost 0) - cost 2) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1065 : checkFrom true (((([] ++ [0]) ++ [0]) ++ [2]) ++ [9]) 9 9 ((((35 - width true 0) - width true 0) - width true 2) - width true 9) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 9) ((((10 - cost 0) - cost 0) - cost 2) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1066 : checkFrom true (((([] ++ [0]) ++ [0]) ++ [2]) ++ [12]) 9 12 ((((35 - width true 0) - width true 0) - width true 2) - width true 12) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 12) ((((10 - cost 0) - cost 0) - cost 2) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1067 : checkFrom true (((([] ++ [0]) ++ [0]) ++ [2]) ++ [13]) 9 13 ((((35 - width true 0) - width true 0) - width true 2) - width true 13) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 13) ((((10 - cost 0) - cost 0) - cost 2) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1068 : checkFrom true (((([] ++ [0]) ++ [0]) ++ [2]) ++ [14]) 9 14 ((((35 - width true 0) - width true 0) - width true 2) - width true 14) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 14) ((((10 - cost 0) - cost 0) - cost 2) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1069 : checkFrom true (((([] ++ [0]) ++ [0]) ++ [2]) ++ [16]) 9 16 ((((35 - width true 0) - width true 0) - width true 2) - width true 16) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 16) ((((10 - cost 0) - cost 0) - cost 2) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1070 : checkFrom true (((([] ++ [0]) ++ [0]) ++ [2]) ++ [18]) 9 18 ((((35 - width true 0) - width true 0) - width true 2) - width true 18) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 18) ((((10 - cost 0) - cost 0) - cost 2) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1071 : checkFrom true (((([] ++ [0]) ++ [0]) ++ [2]) ++ [21]) 9 21 ((((35 - width true 0) - width true 0) - width true 2) - width true 21) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 21) ((((10 - cost 0) - cost 0) - cost 2) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1072 : checkFrom true (((([] ++ [0]) ++ [0]) ++ [2]) ++ [22]) 9 22 ((((35 - width true 0) - width true 0) - width true 2) - width true 22) ((((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) - isAnchor 22) ((((10 - cost 0) - cost 0) - cost 2) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1061 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [2]) 10 2 (((35 - width true 0) - width true 0) - width true 2) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) (((10 - cost 0) - cost 0) - cost 2) = true :=
  checkFrom_split true ((([] ++ [0]) ++ [0]) ++ [2]) 9 2 (((35 - width true 0) - width true 0) - width true 2) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 2) (((10 - cost 0) - cost 0) - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1062
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1063
      · exact chk1064
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1065
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1066
      · exact chk1067
      · exact chk1068
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1069
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1070
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1071
      · exact chk1072
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1073 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [3]) 10 3 (((35 - width true 0) - width true 0) - width true 3) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 3) (((10 - cost 0) - cost 0) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1074 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [4]) 10 4 (((35 - width true 0) - width true 0) - width true 4) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 4) (((10 - cost 0) - cost 0) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1075 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [5]) 10 5 (((35 - width true 0) - width true 0) - width true 5) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 5) (((10 - cost 0) - cost 0) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1076 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [6]) 10 6 (((35 - width true 0) - width true 0) - width true 6) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 6) (((10 - cost 0) - cost 0) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1077 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [7]) 10 7 (((35 - width true 0) - width true 0) - width true 7) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 7) (((10 - cost 0) - cost 0) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1078 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [8]) 10 8 (((35 - width true 0) - width true 0) - width true 8) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 8) (((10 - cost 0) - cost 0) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1079 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [9]) 10 9 (((35 - width true 0) - width true 0) - width true 9) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 9) (((10 - cost 0) - cost 0) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1080 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [10]) 10 10 (((35 - width true 0) - width true 0) - width true 10) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 10) (((10 - cost 0) - cost 0) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1081 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [11]) 10 11 (((35 - width true 0) - width true 0) - width true 11) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 11) (((10 - cost 0) - cost 0) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1082 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [12]) 10 12 (((35 - width true 0) - width true 0) - width true 12) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 12) (((10 - cost 0) - cost 0) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1083 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [13]) 10 13 (((35 - width true 0) - width true 0) - width true 13) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 13) (((10 - cost 0) - cost 0) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1084 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [14]) 10 14 (((35 - width true 0) - width true 0) - width true 14) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 14) (((10 - cost 0) - cost 0) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1085 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [15]) 10 15 (((35 - width true 0) - width true 0) - width true 15) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 15) (((10 - cost 0) - cost 0) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1086 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [16]) 10 16 (((35 - width true 0) - width true 0) - width true 16) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 16) (((10 - cost 0) - cost 0) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1087 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [17]) 10 17 (((35 - width true 0) - width true 0) - width true 17) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 17) (((10 - cost 0) - cost 0) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1088 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [18]) 10 18 (((35 - width true 0) - width true 0) - width true 18) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 18) (((10 - cost 0) - cost 0) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1089 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [20]) 10 20 (((35 - width true 0) - width true 0) - width true 20) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 20) (((10 - cost 0) - cost 0) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1090 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [21]) 10 21 (((35 - width true 0) - width true 0) - width true 21) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 21) (((10 - cost 0) - cost 0) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1091 : checkFrom true ((([] ++ [0]) ++ [0]) ++ [22]) 10 22 (((35 - width true 0) - width true 0) - width true 22) (((7 - isAnchor 0) - isAnchor 0) - isAnchor 22) (((10 - cost 0) - cost 0) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1058 : checkFrom true (([] ++ [0]) ++ [0]) 11 0 ((35 - width true 0) - width true 0) ((7 - isAnchor 0) - isAnchor 0) ((10 - cost 0) - cost 0) = true :=
  checkFrom_split true (([] ++ [0]) ++ [0]) 10 0 ((35 - width true 0) - width true 0) ((7 - isAnchor 0) - isAnchor 0) ((10 - cost 0) - cost 0) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1059
      · exact chk1060
      · exact chk1061
      · exact chk1073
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
      · exact chk1084
      · exact chk1085
      · exact chk1086
      · exact chk1087
      · exact chk1088
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1089
      · exact chk1090
      · exact chk1091
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1094 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [1]) 9 1 ((((35 - width true 0) - width true 1) - width true 1) - width true 1) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 1) ((((10 - cost 0) - cost 1) - cost 1) - cost 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1096 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) 8 2 (((((35 - width true 0) - width true 1) - width true 1) - width true 2) - width true 2) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) (((((10 - cost 0) - cost 1) - cost 1) - cost 2) - cost 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1097 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [2]) ++ [3]) 8 3 (((((35 - width true 0) - width true 1) - width true 1) - width true 2) - width true 3) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 3) (((((10 - cost 0) - cost 1) - cost 1) - cost 2) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1098 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [2]) ++ [5]) 8 5 (((((35 - width true 0) - width true 1) - width true 1) - width true 2) - width true 5) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 5) (((((10 - cost 0) - cost 1) - cost 1) - cost 2) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1099 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [2]) ++ [6]) 8 6 (((((35 - width true 0) - width true 1) - width true 1) - width true 2) - width true 6) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 6) (((((10 - cost 0) - cost 1) - cost 1) - cost 2) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1100 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [2]) ++ [7]) 8 7 (((((35 - width true 0) - width true 1) - width true 1) - width true 2) - width true 7) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 7) (((((10 - cost 0) - cost 1) - cost 1) - cost 2) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1101 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [2]) ++ [9]) 8 9 (((((35 - width true 0) - width true 1) - width true 1) - width true 2) - width true 9) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 9) (((((10 - cost 0) - cost 1) - cost 1) - cost 2) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1102 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [2]) ++ [11]) 8 11 (((((35 - width true 0) - width true 1) - width true 1) - width true 2) - width true 11) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 11) (((((10 - cost 0) - cost 1) - cost 1) - cost 2) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1103 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [2]) ++ [12]) 8 12 (((((35 - width true 0) - width true 1) - width true 1) - width true 2) - width true 12) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 12) (((((10 - cost 0) - cost 1) - cost 1) - cost 2) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1104 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [2]) ++ [13]) 8 13 (((((35 - width true 0) - width true 1) - width true 1) - width true 2) - width true 13) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 13) (((((10 - cost 0) - cost 1) - cost 1) - cost 2) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1105 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [2]) ++ [14]) 8 14 (((((35 - width true 0) - width true 1) - width true 1) - width true 2) - width true 14) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 14) (((((10 - cost 0) - cost 1) - cost 1) - cost 2) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1106 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [2]) ++ [15]) 8 15 (((((35 - width true 0) - width true 1) - width true 1) - width true 2) - width true 15) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 15) (((((10 - cost 0) - cost 1) - cost 1) - cost 2) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1107 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [2]) ++ [16]) 8 16 (((((35 - width true 0) - width true 1) - width true 1) - width true 2) - width true 16) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 16) (((((10 - cost 0) - cost 1) - cost 1) - cost 2) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1108 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [2]) ++ [18]) 8 18 (((((35 - width true 0) - width true 1) - width true 1) - width true 2) - width true 18) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 18) (((((10 - cost 0) - cost 1) - cost 1) - cost 2) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1109 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [2]) ++ [20]) 8 20 (((((35 - width true 0) - width true 1) - width true 1) - width true 2) - width true 20) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 20) (((((10 - cost 0) - cost 1) - cost 1) - cost 2) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1110 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [2]) ++ [21]) 8 21 (((((35 - width true 0) - width true 1) - width true 1) - width true 2) - width true 21) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 21) (((((10 - cost 0) - cost 1) - cost 1) - cost 2) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1111 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [1]) ++ [2]) ++ [22]) 8 22 (((((35 - width true 0) - width true 1) - width true 1) - width true 2) - width true 22) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 22) (((((10 - cost 0) - cost 1) - cost 1) - cost 2) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1095 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [2]) 9 2 ((((35 - width true 0) - width true 1) - width true 1) - width true 2) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 2) ((((10 - cost 0) - cost 1) - cost 1) - cost 2) = true :=
  checkFrom_split true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [2]) 8 2 ((((35 - width true 0) - width true 1) - width true 1) - width true 2) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 2) ((((10 - cost 0) - cost 1) - cost 1) - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1096
      · exact chk1097
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1098
      · exact chk1099
      · exact chk1100
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1101
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1102
      · exact chk1103
      · exact chk1104
      · exact chk1105
      · exact chk1106
      · exact chk1107
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1108
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1109
      · exact chk1110
      · exact chk1111
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1112 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [3]) 9 3 ((((35 - width true 0) - width true 1) - width true 1) - width true 3) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 3) ((((10 - cost 0) - cost 1) - cost 1) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1113 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [4]) 9 4 ((((35 - width true 0) - width true 1) - width true 1) - width true 4) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 4) ((((10 - cost 0) - cost 1) - cost 1) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1114 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [5]) 9 5 ((((35 - width true 0) - width true 1) - width true 1) - width true 5) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 5) ((((10 - cost 0) - cost 1) - cost 1) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1115 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [6]) 9 6 ((((35 - width true 0) - width true 1) - width true 1) - width true 6) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 6) ((((10 - cost 0) - cost 1) - cost 1) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1116 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [7]) 9 7 ((((35 - width true 0) - width true 1) - width true 1) - width true 7) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 7) ((((10 - cost 0) - cost 1) - cost 1) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1117 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [8]) 9 8 ((((35 - width true 0) - width true 1) - width true 1) - width true 8) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 8) ((((10 - cost 0) - cost 1) - cost 1) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1118 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [9]) 9 9 ((((35 - width true 0) - width true 1) - width true 1) - width true 9) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 9) ((((10 - cost 0) - cost 1) - cost 1) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1119 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [10]) 9 10 ((((35 - width true 0) - width true 1) - width true 1) - width true 10) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 10) ((((10 - cost 0) - cost 1) - cost 1) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1120 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [11]) 9 11 ((((35 - width true 0) - width true 1) - width true 1) - width true 11) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 11) ((((10 - cost 0) - cost 1) - cost 1) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1121 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [12]) 9 12 ((((35 - width true 0) - width true 1) - width true 1) - width true 12) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 12) ((((10 - cost 0) - cost 1) - cost 1) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1122 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [13]) 9 13 ((((35 - width true 0) - width true 1) - width true 1) - width true 13) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 13) ((((10 - cost 0) - cost 1) - cost 1) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1123 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [14]) 9 14 ((((35 - width true 0) - width true 1) - width true 1) - width true 14) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 14) ((((10 - cost 0) - cost 1) - cost 1) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1124 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [15]) 9 15 ((((35 - width true 0) - width true 1) - width true 1) - width true 15) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 15) ((((10 - cost 0) - cost 1) - cost 1) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1125 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [16]) 9 16 ((((35 - width true 0) - width true 1) - width true 1) - width true 16) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 16) ((((10 - cost 0) - cost 1) - cost 1) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1126 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [17]) 9 17 ((((35 - width true 0) - width true 1) - width true 1) - width true 17) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 17) ((((10 - cost 0) - cost 1) - cost 1) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1127 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [18]) 9 18 ((((35 - width true 0) - width true 1) - width true 1) - width true 18) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 18) ((((10 - cost 0) - cost 1) - cost 1) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1128 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [19]) 9 19 ((((35 - width true 0) - width true 1) - width true 1) - width true 19) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 19) ((((10 - cost 0) - cost 1) - cost 1) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1129 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [20]) 9 20 ((((35 - width true 0) - width true 1) - width true 1) - width true 20) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 20) ((((10 - cost 0) - cost 1) - cost 1) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1130 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [21]) 9 21 ((((35 - width true 0) - width true 1) - width true 1) - width true 21) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 21) ((((10 - cost 0) - cost 1) - cost 1) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1131 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [1]) ++ [22]) 9 22 ((((35 - width true 0) - width true 1) - width true 1) - width true 22) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) - isAnchor 22) ((((10 - cost 0) - cost 1) - cost 1) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1093 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [1]) 10 1 (((35 - width true 0) - width true 1) - width true 1) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) (((10 - cost 0) - cost 1) - cost 1) = true :=
  checkFrom_split true ((([] ++ [0]) ++ [1]) ++ [1]) 9 1 (((35 - width true 0) - width true 1) - width true 1) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 1) (((10 - cost 0) - cost 1) - cost 1) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1094
      · exact chk1095
      · exact chk1112
      · exact chk1113
      · exact chk1114
      · exact chk1115
      · exact chk1116
      · exact chk1117
      · exact chk1118
      · exact chk1119
      · exact chk1120
      · exact chk1121
      · exact chk1122
      · exact chk1123
      · exact chk1124
      · exact chk1125
      · exact chk1126
      · exact chk1127
      · exact chk1128
      · exact chk1129
      · exact chk1130
      · exact chk1131
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1134 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [2]) ++ [2]) ++ [3]) 8 3 (((((35 - width true 0) - width true 1) - width true 2) - width true 2) - width true 3) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 3) (((((10 - cost 0) - cost 1) - cost 2) - cost 2) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1135 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [2]) ++ [2]) ++ [6]) 8 6 (((((35 - width true 0) - width true 1) - width true 2) - width true 2) - width true 6) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 6) (((((10 - cost 0) - cost 1) - cost 2) - cost 2) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1136 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [2]) ++ [2]) ++ [7]) 8 7 (((((35 - width true 0) - width true 1) - width true 2) - width true 2) - width true 7) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 7) (((((10 - cost 0) - cost 1) - cost 2) - cost 2) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1137 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [2]) ++ [2]) ++ [9]) 8 9 (((((35 - width true 0) - width true 1) - width true 2) - width true 2) - width true 9) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 9) (((((10 - cost 0) - cost 1) - cost 2) - cost 2) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1138 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [2]) ++ [2]) ++ [12]) 8 12 (((((35 - width true 0) - width true 1) - width true 2) - width true 2) - width true 12) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 12) (((((10 - cost 0) - cost 1) - cost 2) - cost 2) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1139 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [2]) ++ [2]) ++ [13]) 8 13 (((((35 - width true 0) - width true 1) - width true 2) - width true 2) - width true 13) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 13) (((((10 - cost 0) - cost 1) - cost 2) - cost 2) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1140 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [2]) ++ [2]) ++ [14]) 8 14 (((((35 - width true 0) - width true 1) - width true 2) - width true 2) - width true 14) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 14) (((((10 - cost 0) - cost 1) - cost 2) - cost 2) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1141 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [2]) ++ [2]) ++ [16]) 8 16 (((((35 - width true 0) - width true 1) - width true 2) - width true 2) - width true 16) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 16) (((((10 - cost 0) - cost 1) - cost 2) - cost 2) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1142 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [2]) ++ [2]) ++ [18]) 8 18 (((((35 - width true 0) - width true 1) - width true 2) - width true 2) - width true 18) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 18) (((((10 - cost 0) - cost 1) - cost 2) - cost 2) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1143 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [2]) ++ [2]) ++ [21]) 8 21 (((((35 - width true 0) - width true 1) - width true 2) - width true 2) - width true 21) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 21) (((((10 - cost 0) - cost 1) - cost 2) - cost 2) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1144 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [2]) ++ [2]) ++ [22]) 8 22 (((((35 - width true 0) - width true 1) - width true 2) - width true 2) - width true 22) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 22) (((((10 - cost 0) - cost 1) - cost 2) - cost 2) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1133 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [2]) 9 2 ((((35 - width true 0) - width true 1) - width true 2) - width true 2) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 2) ((((10 - cost 0) - cost 1) - cost 2) - cost 2) = true :=
  checkFrom_split true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [2]) 8 2 ((((35 - width true 0) - width true 1) - width true 2) - width true 2) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 2) ((((10 - cost 0) - cost 1) - cost 2) - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1134
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1135
      · exact chk1136
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1137
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1138
      · exact chk1139
      · exact chk1140
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1141
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1142
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1143
      · exact chk1144
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1145 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [3]) 9 3 ((((35 - width true 0) - width true 1) - width true 2) - width true 3) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 3) ((((10 - cost 0) - cost 1) - cost 2) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1146 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [4]) 9 4 ((((35 - width true 0) - width true 1) - width true 2) - width true 4) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 4) ((((10 - cost 0) - cost 1) - cost 2) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1147 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [5]) 9 5 ((((35 - width true 0) - width true 1) - width true 2) - width true 5) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 5) ((((10 - cost 0) - cost 1) - cost 2) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1148 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [6]) 9 6 ((((35 - width true 0) - width true 1) - width true 2) - width true 6) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 6) ((((10 - cost 0) - cost 1) - cost 2) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1150 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [2]) ++ [7]) ++ [7]) 8 7 (((((35 - width true 0) - width true 1) - width true 2) - width true 7) - width true 7) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 7) - isAnchor 7) (((((10 - cost 0) - cost 1) - cost 2) - cost 7) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1151 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [2]) ++ [7]) ++ [9]) 8 9 (((((35 - width true 0) - width true 1) - width true 2) - width true 7) - width true 9) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 7) - isAnchor 9) (((((10 - cost 0) - cost 1) - cost 2) - cost 7) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1152 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [2]) ++ [7]) ++ [11]) 8 11 (((((35 - width true 0) - width true 1) - width true 2) - width true 7) - width true 11) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 7) - isAnchor 11) (((((10 - cost 0) - cost 1) - cost 2) - cost 7) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1153 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [2]) ++ [7]) ++ [12]) 8 12 (((((35 - width true 0) - width true 1) - width true 2) - width true 7) - width true 12) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 7) - isAnchor 12) (((((10 - cost 0) - cost 1) - cost 2) - cost 7) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1154 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [2]) ++ [7]) ++ [13]) 8 13 (((((35 - width true 0) - width true 1) - width true 2) - width true 7) - width true 13) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 7) - isAnchor 13) (((((10 - cost 0) - cost 1) - cost 2) - cost 7) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1155 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [2]) ++ [7]) ++ [14]) 8 14 (((((35 - width true 0) - width true 1) - width true 2) - width true 7) - width true 14) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 7) - isAnchor 14) (((((10 - cost 0) - cost 1) - cost 2) - cost 7) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1156 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [2]) ++ [7]) ++ [15]) 8 15 (((((35 - width true 0) - width true 1) - width true 2) - width true 7) - width true 15) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 7) - isAnchor 15) (((((10 - cost 0) - cost 1) - cost 2) - cost 7) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1157 : checkFrom true ((((([] ++ [0]) ++ [1]) ++ [2]) ++ [7]) ++ [16]) 8 16 (((((35 - width true 0) - width true 1) - width true 2) - width true 7) - width true 16) (((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 7) - isAnchor 16) (((((10 - cost 0) - cost 1) - cost 2) - cost 7) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1149 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [7]) 9 7 ((((35 - width true 0) - width true 1) - width true 2) - width true 7) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 7) ((((10 - cost 0) - cost 1) - cost 2) - cost 7) = true :=
  checkFrom_split true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [7]) 8 7 ((((35 - width true 0) - width true 1) - width true 2) - width true 7) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 7) ((((10 - cost 0) - cost 1) - cost 2) - cost 7) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1150
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1151
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1152
      · exact chk1153
      · exact chk1154
      · exact chk1155
      · exact chk1156
      · exact chk1157
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1158 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [8]) 9 8 ((((35 - width true 0) - width true 1) - width true 2) - width true 8) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 8) ((((10 - cost 0) - cost 1) - cost 2) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1159 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [9]) 9 9 ((((35 - width true 0) - width true 1) - width true 2) - width true 9) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 9) ((((10 - cost 0) - cost 1) - cost 2) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1160 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [10]) 9 10 ((((35 - width true 0) - width true 1) - width true 2) - width true 10) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 10) ((((10 - cost 0) - cost 1) - cost 2) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1161 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [11]) 9 11 ((((35 - width true 0) - width true 1) - width true 2) - width true 11) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 11) ((((10 - cost 0) - cost 1) - cost 2) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1162 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [12]) 9 12 ((((35 - width true 0) - width true 1) - width true 2) - width true 12) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 12) ((((10 - cost 0) - cost 1) - cost 2) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1163 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [13]) 9 13 ((((35 - width true 0) - width true 1) - width true 2) - width true 13) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 13) ((((10 - cost 0) - cost 1) - cost 2) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1164 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [14]) 9 14 ((((35 - width true 0) - width true 1) - width true 2) - width true 14) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 14) ((((10 - cost 0) - cost 1) - cost 2) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1165 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [15]) 9 15 ((((35 - width true 0) - width true 1) - width true 2) - width true 15) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 15) ((((10 - cost 0) - cost 1) - cost 2) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1166 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [16]) 9 16 ((((35 - width true 0) - width true 1) - width true 2) - width true 16) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 16) ((((10 - cost 0) - cost 1) - cost 2) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1167 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [17]) 9 17 ((((35 - width true 0) - width true 1) - width true 2) - width true 17) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 17) ((((10 - cost 0) - cost 1) - cost 2) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1168 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [18]) 9 18 ((((35 - width true 0) - width true 1) - width true 2) - width true 18) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 18) ((((10 - cost 0) - cost 1) - cost 2) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1169 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [20]) 9 20 ((((35 - width true 0) - width true 1) - width true 2) - width true 20) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 20) ((((10 - cost 0) - cost 1) - cost 2) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1170 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [21]) 9 21 ((((35 - width true 0) - width true 1) - width true 2) - width true 21) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 21) ((((10 - cost 0) - cost 1) - cost 2) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1171 : checkFrom true (((([] ++ [0]) ++ [1]) ++ [2]) ++ [22]) 9 22 ((((35 - width true 0) - width true 1) - width true 2) - width true 22) ((((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) - isAnchor 22) ((((10 - cost 0) - cost 1) - cost 2) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1132 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [2]) 10 2 (((35 - width true 0) - width true 1) - width true 2) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) (((10 - cost 0) - cost 1) - cost 2) = true :=
  checkFrom_split true ((([] ++ [0]) ++ [1]) ++ [2]) 9 2 (((35 - width true 0) - width true 1) - width true 2) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 2) (((10 - cost 0) - cost 1) - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1133
      · exact chk1145
      · exact chk1146
      · exact chk1147
      · exact chk1148
      · exact chk1149
      · exact chk1158
      · exact chk1159
      · exact chk1160
      · exact chk1161
      · exact chk1162
      · exact chk1163
      · exact chk1164
      · exact chk1165
      · exact chk1166
      · exact chk1167
      · exact chk1168
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1169
      · exact chk1170
      · exact chk1171
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1172 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [3]) 10 3 (((35 - width true 0) - width true 1) - width true 3) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 3) (((10 - cost 0) - cost 1) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1173 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [4]) 10 4 (((35 - width true 0) - width true 1) - width true 4) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 4) (((10 - cost 0) - cost 1) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1174 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [5]) 10 5 (((35 - width true 0) - width true 1) - width true 5) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 5) (((10 - cost 0) - cost 1) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1175 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [6]) 10 6 (((35 - width true 0) - width true 1) - width true 6) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 6) (((10 - cost 0) - cost 1) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1176 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [7]) 10 7 (((35 - width true 0) - width true 1) - width true 7) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 7) (((10 - cost 0) - cost 1) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1177 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [8]) 10 8 (((35 - width true 0) - width true 1) - width true 8) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 8) (((10 - cost 0) - cost 1) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1178 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [9]) 10 9 (((35 - width true 0) - width true 1) - width true 9) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 9) (((10 - cost 0) - cost 1) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1179 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [10]) 10 10 (((35 - width true 0) - width true 1) - width true 10) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 10) (((10 - cost 0) - cost 1) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1180 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [11]) 10 11 (((35 - width true 0) - width true 1) - width true 11) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 11) (((10 - cost 0) - cost 1) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1181 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [12]) 10 12 (((35 - width true 0) - width true 1) - width true 12) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 12) (((10 - cost 0) - cost 1) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1182 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [13]) 10 13 (((35 - width true 0) - width true 1) - width true 13) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 13) (((10 - cost 0) - cost 1) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1183 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [14]) 10 14 (((35 - width true 0) - width true 1) - width true 14) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 14) (((10 - cost 0) - cost 1) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1184 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [15]) 10 15 (((35 - width true 0) - width true 1) - width true 15) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 15) (((10 - cost 0) - cost 1) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1185 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [16]) 10 16 (((35 - width true 0) - width true 1) - width true 16) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 16) (((10 - cost 0) - cost 1) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1186 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [17]) 10 17 (((35 - width true 0) - width true 1) - width true 17) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 17) (((10 - cost 0) - cost 1) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1187 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [18]) 10 18 (((35 - width true 0) - width true 1) - width true 18) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 18) (((10 - cost 0) - cost 1) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1188 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [19]) 10 19 (((35 - width true 0) - width true 1) - width true 19) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 19) (((10 - cost 0) - cost 1) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1189 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [20]) 10 20 (((35 - width true 0) - width true 1) - width true 20) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 20) (((10 - cost 0) - cost 1) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1190 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [21]) 10 21 (((35 - width true 0) - width true 1) - width true 21) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 21) (((10 - cost 0) - cost 1) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1191 : checkFrom true ((([] ++ [0]) ++ [1]) ++ [22]) 10 22 (((35 - width true 0) - width true 1) - width true 22) (((7 - isAnchor 0) - isAnchor 1) - isAnchor 22) (((10 - cost 0) - cost 1) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1092 : checkFrom true (([] ++ [0]) ++ [1]) 11 1 ((35 - width true 0) - width true 1) ((7 - isAnchor 0) - isAnchor 1) ((10 - cost 0) - cost 1) = true :=
  checkFrom_split true (([] ++ [0]) ++ [1]) 10 1 ((35 - width true 0) - width true 1) ((7 - isAnchor 0) - isAnchor 1) ((10 - cost 0) - cost 1) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1093
      · exact chk1132
      · exact chk1172
      · exact chk1173
      · exact chk1174
      · exact chk1175
      · exact chk1176
      · exact chk1177
      · exact chk1178
      · exact chk1179
      · exact chk1180
      · exact chk1181
      · exact chk1182
      · exact chk1183
      · exact chk1184
      · exact chk1185
      · exact chk1186
      · exact chk1187
      · exact chk1188
      · exact chk1189
      · exact chk1190
      · exact chk1191
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1194 : checkFrom true (((([] ++ [0]) ++ [2]) ++ [2]) ++ [2]) 9 2 ((((35 - width true 0) - width true 2) - width true 2) - width true 2) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 2) ((((10 - cost 0) - cost 2) - cost 2) - cost 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1195 : checkFrom true (((([] ++ [0]) ++ [2]) ++ [2]) ++ [3]) 9 3 ((((35 - width true 0) - width true 2) - width true 2) - width true 3) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 3) ((((10 - cost 0) - cost 2) - cost 2) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1196 : checkFrom true (((([] ++ [0]) ++ [2]) ++ [2]) ++ [4]) 9 4 ((((35 - width true 0) - width true 2) - width true 2) - width true 4) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 4) ((((10 - cost 0) - cost 2) - cost 2) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1197 : checkFrom true (((([] ++ [0]) ++ [2]) ++ [2]) ++ [5]) 9 5 ((((35 - width true 0) - width true 2) - width true 2) - width true 5) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 5) ((((10 - cost 0) - cost 2) - cost 2) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1198 : checkFrom true (((([] ++ [0]) ++ [2]) ++ [2]) ++ [6]) 9 6 ((((35 - width true 0) - width true 2) - width true 2) - width true 6) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 6) ((((10 - cost 0) - cost 2) - cost 2) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1200 : checkFrom true ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [7]) ++ [7]) 8 7 (((((35 - width true 0) - width true 2) - width true 2) - width true 7) - width true 7) (((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 7) (((((10 - cost 0) - cost 2) - cost 2) - cost 7) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1201 : checkFrom true ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [7]) ++ [9]) 8 9 (((((35 - width true 0) - width true 2) - width true 2) - width true 7) - width true 9) (((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 9) (((((10 - cost 0) - cost 2) - cost 2) - cost 7) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1202 : checkFrom true ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [7]) ++ [12]) 8 12 (((((35 - width true 0) - width true 2) - width true 2) - width true 7) - width true 12) (((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 12) (((((10 - cost 0) - cost 2) - cost 2) - cost 7) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1203 : checkFrom true ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [7]) ++ [13]) 8 13 (((((35 - width true 0) - width true 2) - width true 2) - width true 7) - width true 13) (((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 13) (((((10 - cost 0) - cost 2) - cost 2) - cost 7) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1204 : checkFrom true ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [7]) ++ [14]) 8 14 (((((35 - width true 0) - width true 2) - width true 2) - width true 7) - width true 14) (((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 14) (((((10 - cost 0) - cost 2) - cost 2) - cost 7) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1205 : checkFrom true ((((([] ++ [0]) ++ [2]) ++ [2]) ++ [7]) ++ [16]) 8 16 (((((35 - width true 0) - width true 2) - width true 2) - width true 7) - width true 16) (((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 16) (((((10 - cost 0) - cost 2) - cost 2) - cost 7) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1199 : checkFrom true (((([] ++ [0]) ++ [2]) ++ [2]) ++ [7]) 9 7 ((((35 - width true 0) - width true 2) - width true 2) - width true 7) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 7) ((((10 - cost 0) - cost 2) - cost 2) - cost 7) = true :=
  checkFrom_split true (((([] ++ [0]) ++ [2]) ++ [2]) ++ [7]) 8 7 ((((35 - width true 0) - width true 2) - width true 2) - width true 7) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 7) ((((10 - cost 0) - cost 2) - cost 2) - cost 7) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1200
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1201
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1202
      · exact chk1203
      · exact chk1204
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1205
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1206 : checkFrom true (((([] ++ [0]) ++ [2]) ++ [2]) ++ [9]) 9 9 ((((35 - width true 0) - width true 2) - width true 2) - width true 9) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 9) ((((10 - cost 0) - cost 2) - cost 2) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1207 : checkFrom true (((([] ++ [0]) ++ [2]) ++ [2]) ++ [11]) 9 11 ((((35 - width true 0) - width true 2) - width true 2) - width true 11) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 11) ((((10 - cost 0) - cost 2) - cost 2) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1208 : checkFrom true (((([] ++ [0]) ++ [2]) ++ [2]) ++ [12]) 9 12 ((((35 - width true 0) - width true 2) - width true 2) - width true 12) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 12) ((((10 - cost 0) - cost 2) - cost 2) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1209 : checkFrom true (((([] ++ [0]) ++ [2]) ++ [2]) ++ [13]) 9 13 ((((35 - width true 0) - width true 2) - width true 2) - width true 13) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 13) ((((10 - cost 0) - cost 2) - cost 2) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1210 : checkFrom true (((([] ++ [0]) ++ [2]) ++ [2]) ++ [14]) 9 14 ((((35 - width true 0) - width true 2) - width true 2) - width true 14) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 14) ((((10 - cost 0) - cost 2) - cost 2) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1211 : checkFrom true (((([] ++ [0]) ++ [2]) ++ [2]) ++ [15]) 9 15 ((((35 - width true 0) - width true 2) - width true 2) - width true 15) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 15) ((((10 - cost 0) - cost 2) - cost 2) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1212 : checkFrom true (((([] ++ [0]) ++ [2]) ++ [2]) ++ [16]) 9 16 ((((35 - width true 0) - width true 2) - width true 2) - width true 16) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 16) ((((10 - cost 0) - cost 2) - cost 2) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1213 : checkFrom true (((([] ++ [0]) ++ [2]) ++ [2]) ++ [18]) 9 18 ((((35 - width true 0) - width true 2) - width true 2) - width true 18) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 18) ((((10 - cost 0) - cost 2) - cost 2) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1214 : checkFrom true (((([] ++ [0]) ++ [2]) ++ [2]) ++ [20]) 9 20 ((((35 - width true 0) - width true 2) - width true 2) - width true 20) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 20) ((((10 - cost 0) - cost 2) - cost 2) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1215 : checkFrom true (((([] ++ [0]) ++ [2]) ++ [2]) ++ [21]) 9 21 ((((35 - width true 0) - width true 2) - width true 2) - width true 21) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 21) ((((10 - cost 0) - cost 2) - cost 2) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1216 : checkFrom true (((([] ++ [0]) ++ [2]) ++ [2]) ++ [22]) 9 22 ((((35 - width true 0) - width true 2) - width true 2) - width true 22) ((((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) - isAnchor 22) ((((10 - cost 0) - cost 2) - cost 2) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1193 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [2]) 10 2 (((35 - width true 0) - width true 2) - width true 2) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) (((10 - cost 0) - cost 2) - cost 2) = true :=
  checkFrom_split true ((([] ++ [0]) ++ [2]) ++ [2]) 9 2 (((35 - width true 0) - width true 2) - width true 2) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 2) (((10 - cost 0) - cost 2) - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1194
      · exact chk1195
      · exact chk1196
      · exact chk1197
      · exact chk1198
      · exact chk1199
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1206
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1207
      · exact chk1208
      · exact chk1209
      · exact chk1210
      · exact chk1211
      · exact chk1212
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1213
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1214
      · exact chk1215
      · exact chk1216
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1217 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [3]) 10 3 (((35 - width true 0) - width true 2) - width true 3) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 3) (((10 - cost 0) - cost 2) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1218 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [4]) 10 4 (((35 - width true 0) - width true 2) - width true 4) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 4) (((10 - cost 0) - cost 2) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1219 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [5]) 10 5 (((35 - width true 0) - width true 2) - width true 5) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 5) (((10 - cost 0) - cost 2) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1220 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [6]) 10 6 (((35 - width true 0) - width true 2) - width true 6) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 6) (((10 - cost 0) - cost 2) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1221 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [7]) 10 7 (((35 - width true 0) - width true 2) - width true 7) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 7) (((10 - cost 0) - cost 2) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1222 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [8]) 10 8 (((35 - width true 0) - width true 2) - width true 8) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 8) (((10 - cost 0) - cost 2) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1223 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [9]) 10 9 (((35 - width true 0) - width true 2) - width true 9) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 9) (((10 - cost 0) - cost 2) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1224 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [10]) 10 10 (((35 - width true 0) - width true 2) - width true 10) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 10) (((10 - cost 0) - cost 2) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1225 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [11]) 10 11 (((35 - width true 0) - width true 2) - width true 11) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 11) (((10 - cost 0) - cost 2) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1226 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [12]) 10 12 (((35 - width true 0) - width true 2) - width true 12) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 12) (((10 - cost 0) - cost 2) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1227 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [13]) 10 13 (((35 - width true 0) - width true 2) - width true 13) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 13) (((10 - cost 0) - cost 2) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1228 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [14]) 10 14 (((35 - width true 0) - width true 2) - width true 14) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 14) (((10 - cost 0) - cost 2) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1229 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [15]) 10 15 (((35 - width true 0) - width true 2) - width true 15) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 15) (((10 - cost 0) - cost 2) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1230 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [16]) 10 16 (((35 - width true 0) - width true 2) - width true 16) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 16) (((10 - cost 0) - cost 2) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1231 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [17]) 10 17 (((35 - width true 0) - width true 2) - width true 17) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 17) (((10 - cost 0) - cost 2) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1232 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [18]) 10 18 (((35 - width true 0) - width true 2) - width true 18) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 18) (((10 - cost 0) - cost 2) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1233 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [19]) 10 19 (((35 - width true 0) - width true 2) - width true 19) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 19) (((10 - cost 0) - cost 2) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1234 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [20]) 10 20 (((35 - width true 0) - width true 2) - width true 20) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 20) (((10 - cost 0) - cost 2) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1235 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [21]) 10 21 (((35 - width true 0) - width true 2) - width true 21) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 21) (((10 - cost 0) - cost 2) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1236 : checkFrom true ((([] ++ [0]) ++ [2]) ++ [22]) 10 22 (((35 - width true 0) - width true 2) - width true 22) (((7 - isAnchor 0) - isAnchor 2) - isAnchor 22) (((10 - cost 0) - cost 2) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1192 : checkFrom true (([] ++ [0]) ++ [2]) 11 2 ((35 - width true 0) - width true 2) ((7 - isAnchor 0) - isAnchor 2) ((10 - cost 0) - cost 2) = true :=
  checkFrom_split true (([] ++ [0]) ++ [2]) 10 2 ((35 - width true 0) - width true 2) ((7 - isAnchor 0) - isAnchor 2) ((10 - cost 0) - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1193
      · exact chk1217
      · exact chk1218
      · exact chk1219
      · exact chk1220
      · exact chk1221
      · exact chk1222
      · exact chk1223
      · exact chk1224
      · exact chk1225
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
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1237 : checkFrom true (([] ++ [0]) ++ [3]) 11 3 ((35 - width true 0) - width true 3) ((7 - isAnchor 0) - isAnchor 3) ((10 - cost 0) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1238 : checkFrom true (([] ++ [0]) ++ [4]) 11 4 ((35 - width true 0) - width true 4) ((7 - isAnchor 0) - isAnchor 4) ((10 - cost 0) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1239 : checkFrom true (([] ++ [0]) ++ [5]) 11 5 ((35 - width true 0) - width true 5) ((7 - isAnchor 0) - isAnchor 5) ((10 - cost 0) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1240 : checkFrom true (([] ++ [0]) ++ [6]) 11 6 ((35 - width true 0) - width true 6) ((7 - isAnchor 0) - isAnchor 6) ((10 - cost 0) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1241 : checkFrom true (([] ++ [0]) ++ [7]) 11 7 ((35 - width true 0) - width true 7) ((7 - isAnchor 0) - isAnchor 7) ((10 - cost 0) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1242 : checkFrom true (([] ++ [0]) ++ [8]) 11 8 ((35 - width true 0) - width true 8) ((7 - isAnchor 0) - isAnchor 8) ((10 - cost 0) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1243 : checkFrom true (([] ++ [0]) ++ [9]) 11 9 ((35 - width true 0) - width true 9) ((7 - isAnchor 0) - isAnchor 9) ((10 - cost 0) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1244 : checkFrom true (([] ++ [0]) ++ [10]) 11 10 ((35 - width true 0) - width true 10) ((7 - isAnchor 0) - isAnchor 10) ((10 - cost 0) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1245 : checkFrom true (([] ++ [0]) ++ [11]) 11 11 ((35 - width true 0) - width true 11) ((7 - isAnchor 0) - isAnchor 11) ((10 - cost 0) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1246 : checkFrom true (([] ++ [0]) ++ [12]) 11 12 ((35 - width true 0) - width true 12) ((7 - isAnchor 0) - isAnchor 12) ((10 - cost 0) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1247 : checkFrom true (([] ++ [0]) ++ [13]) 11 13 ((35 - width true 0) - width true 13) ((7 - isAnchor 0) - isAnchor 13) ((10 - cost 0) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1248 : checkFrom true (([] ++ [0]) ++ [14]) 11 14 ((35 - width true 0) - width true 14) ((7 - isAnchor 0) - isAnchor 14) ((10 - cost 0) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1249 : checkFrom true (([] ++ [0]) ++ [15]) 11 15 ((35 - width true 0) - width true 15) ((7 - isAnchor 0) - isAnchor 15) ((10 - cost 0) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1250 : checkFrom true (([] ++ [0]) ++ [16]) 11 16 ((35 - width true 0) - width true 16) ((7 - isAnchor 0) - isAnchor 16) ((10 - cost 0) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1251 : checkFrom true (([] ++ [0]) ++ [17]) 11 17 ((35 - width true 0) - width true 17) ((7 - isAnchor 0) - isAnchor 17) ((10 - cost 0) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1252 : checkFrom true (([] ++ [0]) ++ [18]) 11 18 ((35 - width true 0) - width true 18) ((7 - isAnchor 0) - isAnchor 18) ((10 - cost 0) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1253 : checkFrom true (([] ++ [0]) ++ [19]) 11 19 ((35 - width true 0) - width true 19) ((7 - isAnchor 0) - isAnchor 19) ((10 - cost 0) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1254 : checkFrom true (([] ++ [0]) ++ [20]) 11 20 ((35 - width true 0) - width true 20) ((7 - isAnchor 0) - isAnchor 20) ((10 - cost 0) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1255 : checkFrom true (([] ++ [0]) ++ [21]) 11 21 ((35 - width true 0) - width true 21) ((7 - isAnchor 0) - isAnchor 21) ((10 - cost 0) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1256 : checkFrom true (([] ++ [0]) ++ [22]) 11 22 ((35 - width true 0) - width true 22) ((7 - isAnchor 0) - isAnchor 22) ((10 - cost 0) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1057 : checkFrom true ([] ++ [0]) 12 0 (35 - width true 0) (7 - isAnchor 0) (10 - cost 0) = true :=
  checkFrom_split true ([] ++ [0]) 11 0 (35 - width true 0) (7 - isAnchor 0) (10 - cost 0) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1058
      · exact chk1092
      · exact chk1192
      · exact chk1237
      · exact chk1238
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
      · exact chk1252
      · exact chk1253
      · exact chk1254
      · exact chk1255
      · exact chk1256
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1263 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) 6 1 (((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) (((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) (((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1264 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) 6 2 (((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) (((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) (((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1265 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) 6 3 (((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) (((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) (((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1266 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [4]) 6 4 (((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 4) (((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 4) (((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1267 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [5]) 6 5 (((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 5) (((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 5) (((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1268 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) 6 6 (((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) (((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 6) (((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1269 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [7]) 6 7 (((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 7) (((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 7) (((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1270 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [9]) 6 9 (((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 9) (((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 9) (((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1271 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [11]) 6 11 (((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 11) (((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 11) (((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1272 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [12]) 6 12 (((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 12) (((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 12) (((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1273 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [13]) 6 13 (((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 13) (((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 13) (((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1274 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [14]) 6 14 (((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 14) (((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 14) (((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1275 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [15]) 6 15 (((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 15) (((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 15) (((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1276 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [16]) 6 16 (((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 16) (((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 16) (((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1277 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [17]) 6 17 (((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 17) (((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 17) (((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1278 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [18]) 6 18 (((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 18) (((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 18) (((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1279 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [20]) 6 20 (((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 20) (((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 20) (((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1280 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [21]) 6 21 (((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 21) (((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 21) (((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1281 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [22]) 6 22 (((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 22) (((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 22) (((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1262 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) 7 1 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) = true :=
  checkFrom_split true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) 6 1 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1263
      · exact chk1264
      · exact chk1265
      · exact chk1266
      · exact chk1267
      · exact chk1268
      · exact chk1269
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1270
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1271
      · exact chk1272
      · exact chk1273
      · exact chk1274
      · exact chk1275
      · exact chk1276
      · exact chk1277
      · exact chk1278
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1279
      · exact chk1280
      · exact chk1281
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1282 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) 7 2 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1283 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) 7 3 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1284 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [4]) 7 4 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 4) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 4) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1285 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [5]) 7 5 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 5) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 5) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1286 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) 7 6 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 6) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1287 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [7]) 7 7 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 7) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 7) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1288 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [8]) 7 8 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 8) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 8) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1289 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [9]) 7 9 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 9) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 9) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1290 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [10]) 7 10 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 10) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 10) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1291 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [11]) 7 11 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 11) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 11) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1292 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [12]) 7 12 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 12) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 12) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1293 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [13]) 7 13 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 13) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 13) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1294 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [14]) 7 14 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 14) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 14) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1295 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [15]) 7 15 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 15) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 15) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1296 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [16]) 7 16 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 16) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 16) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1297 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [17]) 7 17 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 17) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 17) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1298 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [18]) 7 18 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 18) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 18) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1299 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [20]) 7 20 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 20) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 20) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1300 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [21]) 7 21 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 21) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 21) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1301 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [22]) 7 22 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) - width true 22) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 22) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1261 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) 8 1 (((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) (((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) = true :=
  checkFrom_split true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) 7 1 (((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 1) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) (((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 1) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1262
      · exact chk1282
      · exact chk1283
      · exact chk1284
      · exact chk1285
      · exact chk1286
      · exact chk1287
      · exact chk1288
      · exact chk1289
      · exact chk1290
      · exact chk1291
      · exact chk1292
      · exact chk1293
      · exact chk1294
      · exact chk1295
      · exact chk1296
      · exact chk1297
      · exact chk1298
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1299
      · exact chk1300
      · exact chk1301
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1303 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) 7 2 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 2) - cost 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1304 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [3]) 7 3 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 3) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 3) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 2) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1305 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [4]) 7 4 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 4) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 4) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 2) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1306 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [5]) 7 5 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 5) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 5) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 2) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1307 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [6]) 7 6 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 6) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 6) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 2) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1308 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [7]) 7 7 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 7) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 7) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 2) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1309 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [9]) 7 9 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 9) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 9) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 2) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1310 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [10]) 7 10 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 10) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 10) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 2) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1311 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [11]) 7 11 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 11) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 11) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 2) - cost 11) = true :=
  checkFrom_split true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [11]) 6 11 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 11) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 11) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 2) - cost 11) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1312 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [12]) 7 12 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 12) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 12) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 2) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1313 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [13]) 7 13 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 13) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 13) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 2) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1314 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [14]) 7 14 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 14) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 14) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 2) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1315 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [15]) 7 15 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 15) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 15) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 2) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1316 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [16]) 7 16 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 16) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 16) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 2) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1317 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [17]) 7 17 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 17) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 17) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 2) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1318 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [18]) 7 18 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 18) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 18) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 2) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1319 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [20]) 7 20 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 20) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 20) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 2) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1320 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [21]) 7 21 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 21) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 21) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 2) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1321 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [22]) 7 22 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) - width true 22) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 22) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 2) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1302 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) 8 2 (((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) (((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 2) = true :=
  checkFrom_split true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [2]) 7 2 (((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 2) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) (((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1303
      · exact chk1304
      · exact chk1305
      · exact chk1306
      · exact chk1307
      · exact chk1308
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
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
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1319
      · exact chk1320
      · exact chk1321
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1323 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [3]) 7 3 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 3) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 3) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 3) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1324 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [4]) 7 4 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 4) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 4) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1325 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [5]) 7 5 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 5) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 5) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1326 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [6]) 7 6 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 6) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 6) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1327 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [7]) 7 7 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 7) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 7) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1328 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [8]) 7 8 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 8) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 8) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1329 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [9]) 7 9 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 9) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 9) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1330 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [10]) 7 10 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 10) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 10) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1331 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [11]) 7 11 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 11) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 11) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1332 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [12]) 7 12 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 12) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 12) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1333 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [13]) 7 13 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 13) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 13) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1334 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [14]) 7 14 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 14) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 14) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1335 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [15]) 7 15 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 15) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 15) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1336 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [16]) 7 16 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 16) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 16) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1337 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [17]) 7 17 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 17) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 17) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1338 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [18]) 7 18 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 18) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 18) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1339 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [20]) 7 20 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 20) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 20) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1340 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [21]) 7 21 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 21) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 21) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1341 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [22]) 7 22 ((((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) - width true 22) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 22) ((((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 3) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1322 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) 8 3 (((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) (((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 3) = true :=
  checkFrom_split true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) 7 3 (((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 3) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) (((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1323
      · exact chk1324
      · exact chk1325
      · exact chk1326
      · exact chk1327
      · exact chk1328
      · exact chk1329
      · exact chk1330
      · exact chk1331
      · exact chk1332
      · exact chk1333
      · exact chk1334
      · exact chk1335
      · exact chk1336
      · exact chk1337
      · exact chk1338
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1339
      · exact chk1340
      · exact chk1341
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1342 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [4]) 8 4 (((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 4) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 4) (((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1343 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [5]) 8 5 (((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 5) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 5) (((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1344 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [6]) 8 6 (((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 6) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 6) (((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1345 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [7]) 8 7 (((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 7) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 7) (((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1346 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [8]) 8 8 (((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 8) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 8) (((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1347 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [9]) 8 9 (((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 9) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 9) (((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1348 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [10]) 8 10 (((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 10) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 10) (((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1349 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [11]) 8 11 (((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 11) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 11) (((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1350 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [12]) 8 12 (((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 12) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 12) (((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1351 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [13]) 8 13 (((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 13) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 13) (((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1352 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [14]) 8 14 (((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 14) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 14) (((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1353 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [15]) 8 15 (((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 15) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 15) (((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1354 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [16]) 8 16 (((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 16) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 16) (((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1355 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [17]) 8 17 (((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 17) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 17) (((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1356 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [18]) 8 18 (((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 18) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 18) (((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1357 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [19]) 8 19 (((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 19) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 19) (((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1358 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [20]) 8 20 (((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 20) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 20) (((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1359 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [21]) 8 21 (((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 21) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 21) (((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1360 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [22]) 8 22 (((((35 - width true 1) - width true 1) - width true 1) - width true 1) - width true 22) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 22) (((((10 - cost 1) - cost 1) - cost 1) - cost 1) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1260 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) 9 1 ((((35 - width true 1) - width true 1) - width true 1) - width true 1) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) ((((10 - cost 1) - cost 1) - cost 1) - cost 1) = true :=
  checkFrom_split true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [1]) 8 1 ((((35 - width true 1) - width true 1) - width true 1) - width true 1) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 1) ((((10 - cost 1) - cost 1) - cost 1) - cost 1) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1261
      · exact chk1302
      · exact chk1322
      · exact chk1342
      · exact chk1343
      · exact chk1344
      · exact chk1345
      · exact chk1346
      · exact chk1347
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
theorem chk1364 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [22]) 6 22 (((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 2) - width true 22) (((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 22) (((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 2) - cost 2) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1363 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [2]) 7 2 ((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 2) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) ((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 2) - cost 2) = true :=
  checkFrom_split true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [2]) 6 2 ((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 2) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) ((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 2) - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1364
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1365 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [3]) 7 3 ((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 3) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 3) ((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 2) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1366 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [5]) 7 5 ((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 5) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 5) ((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 2) - cost 5) = true :=
  checkFrom_split true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [5]) 6 5 ((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 5) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 5) ((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 2) - cost 5) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1367 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [6]) 7 6 ((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 6) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 6) ((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 2) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1368 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [7]) 7 7 ((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 7) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 7) ((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 2) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1369 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [9]) 7 9 ((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 9) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 9) ((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 2) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1370 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [11]) 7 11 ((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 11) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 11) ((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 2) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1371 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [12]) 7 12 ((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 12) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 12) ((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 2) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1372 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [13]) 7 13 ((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 13) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 13) ((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 2) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1373 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [14]) 7 14 ((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 14) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 14) ((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 2) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1374 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [15]) 7 15 ((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 15) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 15) ((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 2) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1375 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [16]) 7 16 ((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 16) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 16) ((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 2) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1376 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [18]) 7 18 ((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 18) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 18) ((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 2) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1377 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [20]) 7 20 ((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 20) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 20) ((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 2) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1378 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [21]) 7 21 ((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 21) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 21) ((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 2) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1379 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [22]) 7 22 ((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) - width true 22) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 22) ((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 2) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1362 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) 8 2 (((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) (((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 2) = true :=
  checkFrom_split true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [2]) 7 2 (((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 2) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) (((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1363
      · exact chk1365
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1366
      · exact chk1367
      · exact chk1368
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1369
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1370
      · exact chk1371
      · exact chk1372
      · exact chk1373
      · exact chk1374
      · exact chk1375
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1376
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1377
      · exact chk1378
      · exact chk1379
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1380 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [3]) 8 3 (((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 3) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 3) (((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1381 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [4]) 8 4 (((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 4) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 4) (((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1382 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [5]) 8 5 (((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 5) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 5) (((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1383 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [6]) 8 6 (((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 6) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 6) (((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1385 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [7]) ++ [7]) 7 7 ((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 7) - width true 7) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 7) - isAnchor 7) ((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 7) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1386 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [7]) ++ [9]) 7 9 ((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 7) - width true 9) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 7) - isAnchor 9) ((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 7) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1387 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [7]) ++ [10]) 7 10 ((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 7) - width true 10) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 7) - isAnchor 10) ((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 7) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1388 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [7]) ++ [11]) 7 11 ((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 7) - width true 11) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 7) - isAnchor 11) ((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 7) - cost 11) = true :=
  checkFrom_split true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [7]) ++ [11]) 6 11 ((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 7) - width true 11) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 7) - isAnchor 11) ((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 7) - cost 11) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1389 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [7]) ++ [12]) 7 12 ((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 7) - width true 12) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 7) - isAnchor 12) ((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 7) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1390 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [7]) ++ [13]) 7 13 ((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 7) - width true 13) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 7) - isAnchor 13) ((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 7) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1391 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [7]) ++ [14]) 7 14 ((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 7) - width true 14) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 7) - isAnchor 14) ((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 7) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1392 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [7]) ++ [15]) 7 15 ((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 7) - width true 15) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 7) - isAnchor 15) ((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 7) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1393 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [7]) ++ [16]) 7 16 ((((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 7) - width true 16) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 7) - isAnchor 16) ((((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 7) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1384 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [7]) 8 7 (((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 7) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 7) (((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 7) = true :=
  checkFrom_split true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [7]) 7 7 (((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 7) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 7) (((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 7) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1385
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1386
      · exact chk1387
      · exact chk1388
      · exact chk1389
      · exact chk1390
      · exact chk1391
      · exact chk1392
      · exact chk1393
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1394 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [8]) 8 8 (((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 8) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 8) (((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1395 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [9]) 8 9 (((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 9) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 9) (((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1396 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [10]) 8 10 (((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 10) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 10) (((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1397 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [11]) 8 11 (((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 11) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 11) (((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1398 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [12]) 8 12 (((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 12) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 12) (((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1399 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [13]) 8 13 (((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 13) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 13) (((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1400 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [14]) 8 14 (((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 14) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 14) (((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1401 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [15]) 8 15 (((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 15) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 15) (((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1402 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [16]) 8 16 (((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 16) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 16) (((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1403 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [17]) 8 17 (((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 17) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 17) (((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1404 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [18]) 8 18 (((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 18) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 18) (((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1405 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [19]) 8 19 (((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 19) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 19) (((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1406 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [20]) 8 20 (((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 20) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 20) (((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1407 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [21]) 8 21 (((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 21) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 21) (((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1408 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) ++ [22]) 8 22 (((((35 - width true 1) - width true 1) - width true 1) - width true 2) - width true 22) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 22) (((((10 - cost 1) - cost 1) - cost 1) - cost 2) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1361 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) 9 2 ((((35 - width true 1) - width true 1) - width true 1) - width true 2) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) ((((10 - cost 1) - cost 1) - cost 1) - cost 2) = true :=
  checkFrom_split true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [2]) 8 2 ((((35 - width true 1) - width true 1) - width true 1) - width true 2) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 2) ((((10 - cost 1) - cost 1) - cost 1) - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1362
      · exact chk1380
      · exact chk1381
      · exact chk1382
      · exact chk1383
      · exact chk1384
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
      · exact chk1406
      · exact chk1407
      · exact chk1408
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1410 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [3]) 8 3 (((((35 - width true 1) - width true 1) - width true 1) - width true 3) - width true 3) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 3) (((((10 - cost 1) - cost 1) - cost 1) - cost 3) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1411 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [4]) 8 4 (((((35 - width true 1) - width true 1) - width true 1) - width true 3) - width true 4) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 4) (((((10 - cost 1) - cost 1) - cost 1) - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1412 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [5]) 8 5 (((((35 - width true 1) - width true 1) - width true 1) - width true 3) - width true 5) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 5) (((((10 - cost 1) - cost 1) - cost 1) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1413 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [6]) 8 6 (((((35 - width true 1) - width true 1) - width true 1) - width true 3) - width true 6) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 6) (((((10 - cost 1) - cost 1) - cost 1) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1414 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [7]) 8 7 (((((35 - width true 1) - width true 1) - width true 1) - width true 3) - width true 7) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 7) (((((10 - cost 1) - cost 1) - cost 1) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1415 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [8]) 8 8 (((((35 - width true 1) - width true 1) - width true 1) - width true 3) - width true 8) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 8) (((((10 - cost 1) - cost 1) - cost 1) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1416 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [9]) 8 9 (((((35 - width true 1) - width true 1) - width true 1) - width true 3) - width true 9) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 9) (((((10 - cost 1) - cost 1) - cost 1) - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1417 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [10]) 8 10 (((((35 - width true 1) - width true 1) - width true 1) - width true 3) - width true 10) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 10) (((((10 - cost 1) - cost 1) - cost 1) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1418 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [11]) 8 11 (((((35 - width true 1) - width true 1) - width true 1) - width true 3) - width true 11) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 11) (((((10 - cost 1) - cost 1) - cost 1) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1419 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [12]) 8 12 (((((35 - width true 1) - width true 1) - width true 1) - width true 3) - width true 12) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 12) (((((10 - cost 1) - cost 1) - cost 1) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1420 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [13]) 8 13 (((((35 - width true 1) - width true 1) - width true 1) - width true 3) - width true 13) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 13) (((((10 - cost 1) - cost 1) - cost 1) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1421 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [14]) 8 14 (((((35 - width true 1) - width true 1) - width true 1) - width true 3) - width true 14) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 14) (((((10 - cost 1) - cost 1) - cost 1) - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1422 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [15]) 8 15 (((((35 - width true 1) - width true 1) - width true 1) - width true 3) - width true 15) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 15) (((((10 - cost 1) - cost 1) - cost 1) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1423 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [16]) 8 16 (((((35 - width true 1) - width true 1) - width true 1) - width true 3) - width true 16) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 16) (((((10 - cost 1) - cost 1) - cost 1) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1424 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [17]) 8 17 (((((35 - width true 1) - width true 1) - width true 1) - width true 3) - width true 17) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 17) (((((10 - cost 1) - cost 1) - cost 1) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1425 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [18]) 8 18 (((((35 - width true 1) - width true 1) - width true 1) - width true 3) - width true 18) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 18) (((((10 - cost 1) - cost 1) - cost 1) - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1426 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [19]) 8 19 (((((35 - width true 1) - width true 1) - width true 1) - width true 3) - width true 19) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 19) (((((10 - cost 1) - cost 1) - cost 1) - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1427 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [20]) 8 20 (((((35 - width true 1) - width true 1) - width true 1) - width true 3) - width true 20) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 20) (((((10 - cost 1) - cost 1) - cost 1) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1428 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [21]) 8 21 (((((35 - width true 1) - width true 1) - width true 1) - width true 3) - width true 21) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 21) (((((10 - cost 1) - cost 1) - cost 1) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1429 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [22]) 8 22 (((((35 - width true 1) - width true 1) - width true 1) - width true 3) - width true 22) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 22) (((((10 - cost 1) - cost 1) - cost 1) - cost 3) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1409 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) 9 3 ((((35 - width true 1) - width true 1) - width true 1) - width true 3) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) ((((10 - cost 1) - cost 1) - cost 1) - cost 3) = true :=
  checkFrom_split true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [3]) 8 3 ((((35 - width true 1) - width true 1) - width true 1) - width true 3) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 3) ((((10 - cost 1) - cost 1) - cost 1) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1410
      · exact chk1411
      · exact chk1412
      · exact chk1413
      · exact chk1414
      · exact chk1415
      · exact chk1416
      · exact chk1417
      · exact chk1418
      · exact chk1419
      · exact chk1420
      · exact chk1421
      · exact chk1422
      · exact chk1423
      · exact chk1424
      · exact chk1425
      · exact chk1426
      · exact chk1427
      · exact chk1428
      · exact chk1429
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1430 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [4]) 9 4 ((((35 - width true 1) - width true 1) - width true 1) - width true 4) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 4) ((((10 - cost 1) - cost 1) - cost 1) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1431 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [5]) 9 5 ((((35 - width true 1) - width true 1) - width true 1) - width true 5) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 5) ((((10 - cost 1) - cost 1) - cost 1) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1432 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [6]) 9 6 ((((35 - width true 1) - width true 1) - width true 1) - width true 6) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 6) ((((10 - cost 1) - cost 1) - cost 1) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1433 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [7]) 9 7 ((((35 - width true 1) - width true 1) - width true 1) - width true 7) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 7) ((((10 - cost 1) - cost 1) - cost 1) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1434 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [8]) 9 8 ((((35 - width true 1) - width true 1) - width true 1) - width true 8) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 8) ((((10 - cost 1) - cost 1) - cost 1) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1435 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [9]) 9 9 ((((35 - width true 1) - width true 1) - width true 1) - width true 9) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 9) ((((10 - cost 1) - cost 1) - cost 1) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1436 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [10]) 9 10 ((((35 - width true 1) - width true 1) - width true 1) - width true 10) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 10) ((((10 - cost 1) - cost 1) - cost 1) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1437 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [11]) 9 11 ((((35 - width true 1) - width true 1) - width true 1) - width true 11) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 11) ((((10 - cost 1) - cost 1) - cost 1) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1438 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [12]) 9 12 ((((35 - width true 1) - width true 1) - width true 1) - width true 12) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 12) ((((10 - cost 1) - cost 1) - cost 1) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1439 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [13]) 9 13 ((((35 - width true 1) - width true 1) - width true 1) - width true 13) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 13) ((((10 - cost 1) - cost 1) - cost 1) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1440 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [14]) 9 14 ((((35 - width true 1) - width true 1) - width true 1) - width true 14) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 14) ((((10 - cost 1) - cost 1) - cost 1) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1441 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [15]) 9 15 ((((35 - width true 1) - width true 1) - width true 1) - width true 15) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 15) ((((10 - cost 1) - cost 1) - cost 1) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1442 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [16]) 9 16 ((((35 - width true 1) - width true 1) - width true 1) - width true 16) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 16) ((((10 - cost 1) - cost 1) - cost 1) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1443 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [17]) 9 17 ((((35 - width true 1) - width true 1) - width true 1) - width true 17) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 17) ((((10 - cost 1) - cost 1) - cost 1) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1444 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [18]) 9 18 ((((35 - width true 1) - width true 1) - width true 1) - width true 18) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 18) ((((10 - cost 1) - cost 1) - cost 1) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1445 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [19]) 9 19 ((((35 - width true 1) - width true 1) - width true 1) - width true 19) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 19) ((((10 - cost 1) - cost 1) - cost 1) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1446 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [20]) 9 20 ((((35 - width true 1) - width true 1) - width true 1) - width true 20) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 20) ((((10 - cost 1) - cost 1) - cost 1) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1447 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [21]) 9 21 ((((35 - width true 1) - width true 1) - width true 1) - width true 21) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 21) ((((10 - cost 1) - cost 1) - cost 1) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1448 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [1]) ++ [22]) 9 22 ((((35 - width true 1) - width true 1) - width true 1) - width true 22) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) - isAnchor 22) ((((10 - cost 1) - cost 1) - cost 1) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1259 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [1]) 10 1 (((35 - width true 1) - width true 1) - width true 1) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) (((10 - cost 1) - cost 1) - cost 1) = true :=
  checkFrom_split true ((([] ++ [1]) ++ [1]) ++ [1]) 9 1 (((35 - width true 1) - width true 1) - width true 1) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 1) (((10 - cost 1) - cost 1) - cost 1) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1260
      · exact chk1361
      · exact chk1409
      · exact chk1430
      · exact chk1431
      · exact chk1432
      · exact chk1433
      · exact chk1434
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
      · exact chk1448
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1452 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [3]) 7 3 ((((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 2) - width true 3) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) ((((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 2) - cost 3) = true :=
  checkFrom_split true (((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [3]) 6 3 ((((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 2) - width true 3) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) ((((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 2) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1453 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [6]) 7 6 ((((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 2) - width true 6) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 6) ((((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 2) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1454 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [7]) 7 7 ((((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 2) - width true 7) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 7) ((((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 2) - cost 7) = true :=
  checkFrom_split true (((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [7]) 6 7 ((((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 2) - width true 7) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 7) ((((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 2) - cost 7) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1456 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [9]) ++ [9]) 6 9 (((((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 2) - width true 9) - width true 9) (((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 9) - isAnchor 9) (((((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 2) - cost 9) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1457 : checkFrom true ((((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [9]) ++ [14]) 6 14 (((((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 2) - width true 9) - width true 14) (((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 9) - isAnchor 14) (((((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 2) - cost 9) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1455 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [9]) 7 9 ((((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 2) - width true 9) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 9) ((((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 2) - cost 9) = true :=
  checkFrom_split true (((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [9]) 6 9 ((((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 2) - width true 9) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 9) ((((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 2) - cost 9) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1456
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1457
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1458 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [12]) 7 12 ((((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 2) - width true 12) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 12) ((((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 2) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1459 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [13]) 7 13 ((((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 2) - width true 13) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 13) ((((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 2) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1460 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [14]) 7 14 ((((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 2) - width true 14) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 14) ((((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 2) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1461 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [16]) 7 16 ((((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 2) - width true 16) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 16) ((((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 2) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1462 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [18]) 7 18 ((((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 2) - width true 18) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 18) ((((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 2) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1463 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [21]) 7 21 ((((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 2) - width true 21) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 21) ((((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 2) - cost 21) = true :=
  checkFrom_split true (((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [21]) 6 21 ((((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 2) - width true 21) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 21) ((((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 2) - cost 21) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 21 ∨ k = 22 by omega) with rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1464 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [22]) 7 22 ((((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 2) - width true 22) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 22) ((((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 2) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1451 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [2]) 8 2 (((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 2) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) (((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 2) = true :=
  checkFrom_split true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [2]) 7 2 (((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 2) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) (((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1452
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1453
      · exact chk1454
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1455
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1458
      · exact chk1459
      · exact chk1460
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1461
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1462
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1463
      · exact chk1464
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1465 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [3]) 8 3 (((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 3) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 3) (((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1466 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [4]) 8 4 (((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 4) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 4) (((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1467 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [5]) 8 5 (((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 5) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 5) (((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1468 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [6]) 8 6 (((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 6) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 6) (((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1469 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [7]) 8 7 (((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 7) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 7) (((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1470 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [8]) 8 8 (((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 8) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 8) (((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 8) = true :=
  checkFrom_split true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [8]) 7 8 (((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 8) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 8) (((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 8) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1472 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [9]) ++ [9]) 7 9 ((((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 9) - width true 9) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 9) - isAnchor 9) ((((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 9) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1473 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [9]) ++ [11]) 7 11 ((((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 9) - width true 11) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 9) - isAnchor 11) ((((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 9) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1474 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [9]) ++ [12]) 7 12 ((((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 9) - width true 12) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 9) - isAnchor 12) ((((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 9) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1475 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [9]) ++ [13]) 7 13 ((((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 9) - width true 13) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 9) - isAnchor 13) ((((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 9) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1476 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [9]) ++ [14]) 7 14 ((((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 9) - width true 14) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 9) - isAnchor 14) ((((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 9) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1477 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [9]) ++ [15]) 7 15 ((((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 9) - width true 15) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 9) - isAnchor 15) ((((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 9) - cost 15) = true :=
  checkFrom_split true (((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [9]) ++ [15]) 6 15 ((((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 9) - width true 15) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 9) - isAnchor 15) ((((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 9) - cost 15) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1478 : checkFrom true (((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [9]) ++ [16]) 7 16 ((((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 9) - width true 16) ((((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 9) - isAnchor 16) ((((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 9) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1471 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [9]) 8 9 (((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 9) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 9) (((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 9) = true :=
  checkFrom_split true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [9]) 7 9 (((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 9) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 9) (((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 9) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1472
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1473
      · exact chk1474
      · exact chk1475
      · exact chk1476
      · exact chk1477
      · exact chk1478
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1479 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [10]) 8 10 (((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 10) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 10) (((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1480 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [11]) 8 11 (((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 11) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 11) (((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1481 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [12]) 8 12 (((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 12) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 12) (((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1482 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [13]) 8 13 (((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 13) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 13) (((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1483 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [14]) 8 14 (((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 14) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 14) (((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1484 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [15]) 8 15 (((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 15) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 15) (((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1485 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [16]) 8 16 (((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 16) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 16) (((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1486 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [17]) 8 17 (((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 17) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 17) (((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1487 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [18]) 8 18 (((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 18) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 18) (((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1488 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [20]) 8 20 (((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 20) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 20) (((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1489 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [21]) 8 21 (((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 21) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 21) (((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1490 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) ++ [22]) 8 22 (((((35 - width true 1) - width true 1) - width true 2) - width true 2) - width true 22) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 22) (((((10 - cost 1) - cost 1) - cost 2) - cost 2) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1450 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) 9 2 ((((35 - width true 1) - width true 1) - width true 2) - width true 2) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) ((((10 - cost 1) - cost 1) - cost 2) - cost 2) = true :=
  checkFrom_split true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [2]) 8 2 ((((35 - width true 1) - width true 1) - width true 2) - width true 2) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 2) ((((10 - cost 1) - cost 1) - cost 2) - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1451
      · exact chk1465
      · exact chk1466
      · exact chk1467
      · exact chk1468
      · exact chk1469
      · exact chk1470
      · exact chk1471
      · exact chk1479
      · exact chk1480
      · exact chk1481
      · exact chk1482
      · exact chk1483
      · exact chk1484
      · exact chk1485
      · exact chk1486
      · exact chk1487
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1488
      · exact chk1489
      · exact chk1490
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1492 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [3]) 8 3 (((((35 - width true 1) - width true 1) - width true 2) - width true 3) - width true 3) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 3) (((((10 - cost 1) - cost 1) - cost 2) - cost 3) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1493 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [4]) 8 4 (((((35 - width true 1) - width true 1) - width true 2) - width true 3) - width true 4) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 4) (((((10 - cost 1) - cost 1) - cost 2) - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1494 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [5]) 8 5 (((((35 - width true 1) - width true 1) - width true 2) - width true 3) - width true 5) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 5) (((((10 - cost 1) - cost 1) - cost 2) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1495 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [6]) 8 6 (((((35 - width true 1) - width true 1) - width true 2) - width true 3) - width true 6) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 6) (((((10 - cost 1) - cost 1) - cost 2) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1496 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [7]) 8 7 (((((35 - width true 1) - width true 1) - width true 2) - width true 3) - width true 7) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 7) (((((10 - cost 1) - cost 1) - cost 2) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1497 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [8]) 8 8 (((((35 - width true 1) - width true 1) - width true 2) - width true 3) - width true 8) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 8) (((((10 - cost 1) - cost 1) - cost 2) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1498 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [9]) 8 9 (((((35 - width true 1) - width true 1) - width true 2) - width true 3) - width true 9) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 9) (((((10 - cost 1) - cost 1) - cost 2) - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1499 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [10]) 8 10 (((((35 - width true 1) - width true 1) - width true 2) - width true 3) - width true 10) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 10) (((((10 - cost 1) - cost 1) - cost 2) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1500 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [11]) 8 11 (((((35 - width true 1) - width true 1) - width true 2) - width true 3) - width true 11) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 11) (((((10 - cost 1) - cost 1) - cost 2) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1501 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [12]) 8 12 (((((35 - width true 1) - width true 1) - width true 2) - width true 3) - width true 12) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 12) (((((10 - cost 1) - cost 1) - cost 2) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1502 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [13]) 8 13 (((((35 - width true 1) - width true 1) - width true 2) - width true 3) - width true 13) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 13) (((((10 - cost 1) - cost 1) - cost 2) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1503 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [14]) 8 14 (((((35 - width true 1) - width true 1) - width true 2) - width true 3) - width true 14) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 14) (((((10 - cost 1) - cost 1) - cost 2) - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1504 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [15]) 8 15 (((((35 - width true 1) - width true 1) - width true 2) - width true 3) - width true 15) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 15) (((((10 - cost 1) - cost 1) - cost 2) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1505 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [16]) 8 16 (((((35 - width true 1) - width true 1) - width true 2) - width true 3) - width true 16) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 16) (((((10 - cost 1) - cost 1) - cost 2) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1506 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [17]) 8 17 (((((35 - width true 1) - width true 1) - width true 2) - width true 3) - width true 17) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 17) (((((10 - cost 1) - cost 1) - cost 2) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1507 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [18]) 8 18 (((((35 - width true 1) - width true 1) - width true 2) - width true 3) - width true 18) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 18) (((((10 - cost 1) - cost 1) - cost 2) - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1508 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [20]) 8 20 (((((35 - width true 1) - width true 1) - width true 2) - width true 3) - width true 20) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 20) (((((10 - cost 1) - cost 1) - cost 2) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1509 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [21]) 8 21 (((((35 - width true 1) - width true 1) - width true 2) - width true 3) - width true 21) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 21) (((((10 - cost 1) - cost 1) - cost 2) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1510 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) ++ [22]) 8 22 (((((35 - width true 1) - width true 1) - width true 2) - width true 3) - width true 22) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 22) (((((10 - cost 1) - cost 1) - cost 2) - cost 3) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1491 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) 9 3 ((((35 - width true 1) - width true 1) - width true 2) - width true 3) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 3) ((((10 - cost 1) - cost 1) - cost 2) - cost 3) = true :=
  checkFrom_split true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [3]) 8 3 ((((35 - width true 1) - width true 1) - width true 2) - width true 3) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 3) ((((10 - cost 1) - cost 1) - cost 2) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · exact chk1502
      · exact chk1503
      · exact chk1504
      · exact chk1505
      · exact chk1506
      · exact chk1507
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1508
      · exact chk1509
      · exact chk1510
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1511 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [4]) 9 4 ((((35 - width true 1) - width true 1) - width true 2) - width true 4) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 4) ((((10 - cost 1) - cost 1) - cost 2) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1513 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [5]) ++ [5]) 8 5 (((((35 - width true 1) - width true 1) - width true 2) - width true 5) - width true 5) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 5) - isAnchor 5) (((((10 - cost 1) - cost 1) - cost 2) - cost 5) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1514 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [5]) ++ [6]) 8 6 (((((35 - width true 1) - width true 1) - width true 2) - width true 5) - width true 6) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 5) - isAnchor 6) (((((10 - cost 1) - cost 1) - cost 2) - cost 5) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1515 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [5]) ++ [7]) 8 7 (((((35 - width true 1) - width true 1) - width true 2) - width true 5) - width true 7) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 5) - isAnchor 7) (((((10 - cost 1) - cost 1) - cost 2) - cost 5) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1516 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [5]) ++ [9]) 8 9 (((((35 - width true 1) - width true 1) - width true 2) - width true 5) - width true 9) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 5) - isAnchor 9) (((((10 - cost 1) - cost 1) - cost 2) - cost 5) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1517 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [5]) ++ [10]) 8 10 (((((35 - width true 1) - width true 1) - width true 2) - width true 5) - width true 10) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 5) - isAnchor 10) (((((10 - cost 1) - cost 1) - cost 2) - cost 5) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1518 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [5]) ++ [11]) 8 11 (((((35 - width true 1) - width true 1) - width true 2) - width true 5) - width true 11) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 5) - isAnchor 11) (((((10 - cost 1) - cost 1) - cost 2) - cost 5) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1519 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [5]) ++ [12]) 8 12 (((((35 - width true 1) - width true 1) - width true 2) - width true 5) - width true 12) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 5) - isAnchor 12) (((((10 - cost 1) - cost 1) - cost 2) - cost 5) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1520 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [5]) ++ [13]) 8 13 (((((35 - width true 1) - width true 1) - width true 2) - width true 5) - width true 13) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 5) - isAnchor 13) (((((10 - cost 1) - cost 1) - cost 2) - cost 5) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1521 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [5]) ++ [14]) 8 14 (((((35 - width true 1) - width true 1) - width true 2) - width true 5) - width true 14) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 5) - isAnchor 14) (((((10 - cost 1) - cost 1) - cost 2) - cost 5) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1522 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [5]) ++ [15]) 8 15 (((((35 - width true 1) - width true 1) - width true 2) - width true 5) - width true 15) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 5) - isAnchor 15) (((((10 - cost 1) - cost 1) - cost 2) - cost 5) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1523 : checkFrom true ((((([] ++ [1]) ++ [1]) ++ [2]) ++ [5]) ++ [16]) 8 16 (((((35 - width true 1) - width true 1) - width true 2) - width true 5) - width true 16) (((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 5) - isAnchor 16) (((((10 - cost 1) - cost 1) - cost 2) - cost 5) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1512 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [5]) 9 5 ((((35 - width true 1) - width true 1) - width true 2) - width true 5) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 5) ((((10 - cost 1) - cost 1) - cost 2) - cost 5) = true :=
  checkFrom_split true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [5]) 8 5 ((((35 - width true 1) - width true 1) - width true 2) - width true 5) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 5) ((((10 - cost 1) - cost 1) - cost 2) - cost 5) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1513
      · exact chk1514
      · exact chk1515
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1516
      · exact chk1517
      · exact chk1518
      · exact chk1519
      · exact chk1520
      · exact chk1521
      · exact chk1522
      · exact chk1523
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1524 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [6]) 9 6 ((((35 - width true 1) - width true 1) - width true 2) - width true 6) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 6) ((((10 - cost 1) - cost 1) - cost 2) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1525 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [7]) 9 7 ((((35 - width true 1) - width true 1) - width true 2) - width true 7) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 7) ((((10 - cost 1) - cost 1) - cost 2) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1526 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [8]) 9 8 ((((35 - width true 1) - width true 1) - width true 2) - width true 8) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 8) ((((10 - cost 1) - cost 1) - cost 2) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1527 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [9]) 9 9 ((((35 - width true 1) - width true 1) - width true 2) - width true 9) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 9) ((((10 - cost 1) - cost 1) - cost 2) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1528 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [10]) 9 10 ((((35 - width true 1) - width true 1) - width true 2) - width true 10) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 10) ((((10 - cost 1) - cost 1) - cost 2) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1529 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [11]) 9 11 ((((35 - width true 1) - width true 1) - width true 2) - width true 11) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 11) ((((10 - cost 1) - cost 1) - cost 2) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1530 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [12]) 9 12 ((((35 - width true 1) - width true 1) - width true 2) - width true 12) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 12) ((((10 - cost 1) - cost 1) - cost 2) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1531 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [13]) 9 13 ((((35 - width true 1) - width true 1) - width true 2) - width true 13) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 13) ((((10 - cost 1) - cost 1) - cost 2) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1532 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [14]) 9 14 ((((35 - width true 1) - width true 1) - width true 2) - width true 14) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 14) ((((10 - cost 1) - cost 1) - cost 2) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1533 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [15]) 9 15 ((((35 - width true 1) - width true 1) - width true 2) - width true 15) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 15) ((((10 - cost 1) - cost 1) - cost 2) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1534 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [16]) 9 16 ((((35 - width true 1) - width true 1) - width true 2) - width true 16) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 16) ((((10 - cost 1) - cost 1) - cost 2) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1535 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [17]) 9 17 ((((35 - width true 1) - width true 1) - width true 2) - width true 17) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 17) ((((10 - cost 1) - cost 1) - cost 2) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1536 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [18]) 9 18 ((((35 - width true 1) - width true 1) - width true 2) - width true 18) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 18) ((((10 - cost 1) - cost 1) - cost 2) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1537 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [19]) 9 19 ((((35 - width true 1) - width true 1) - width true 2) - width true 19) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 19) ((((10 - cost 1) - cost 1) - cost 2) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1538 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [20]) 9 20 ((((35 - width true 1) - width true 1) - width true 2) - width true 20) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 20) ((((10 - cost 1) - cost 1) - cost 2) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1539 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [21]) 9 21 ((((35 - width true 1) - width true 1) - width true 2) - width true 21) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 21) ((((10 - cost 1) - cost 1) - cost 2) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1540 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [2]) ++ [22]) 9 22 ((((35 - width true 1) - width true 1) - width true 2) - width true 22) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) - isAnchor 22) ((((10 - cost 1) - cost 1) - cost 2) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1449 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [2]) 10 2 (((35 - width true 1) - width true 1) - width true 2) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) (((10 - cost 1) - cost 1) - cost 2) = true :=
  checkFrom_split true ((([] ++ [1]) ++ [1]) ++ [2]) 9 2 (((35 - width true 1) - width true 1) - width true 2) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 2) (((10 - cost 1) - cost 1) - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1450
      · exact chk1491
      · exact chk1511
      · exact chk1512
      · exact chk1524
      · exact chk1525
      · exact chk1526
      · exact chk1527
      · exact chk1528
      · exact chk1529
      · exact chk1530
      · exact chk1531
      · exact chk1532
      · exact chk1533
      · exact chk1534
      · exact chk1535
      · exact chk1536
      · exact chk1537
      · exact chk1538
      · exact chk1539
      · exact chk1540
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1542 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [3]) 9 3 ((((35 - width true 1) - width true 1) - width true 3) - width true 3) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 3) ((((10 - cost 1) - cost 1) - cost 3) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1543 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [4]) 9 4 ((((35 - width true 1) - width true 1) - width true 3) - width true 4) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 4) ((((10 - cost 1) - cost 1) - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1544 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [5]) 9 5 ((((35 - width true 1) - width true 1) - width true 3) - width true 5) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 5) ((((10 - cost 1) - cost 1) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1545 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [6]) 9 6 ((((35 - width true 1) - width true 1) - width true 3) - width true 6) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 6) ((((10 - cost 1) - cost 1) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1546 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [7]) 9 7 ((((35 - width true 1) - width true 1) - width true 3) - width true 7) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 7) ((((10 - cost 1) - cost 1) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1547 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [8]) 9 8 ((((35 - width true 1) - width true 1) - width true 3) - width true 8) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 8) ((((10 - cost 1) - cost 1) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1548 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [9]) 9 9 ((((35 - width true 1) - width true 1) - width true 3) - width true 9) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 9) ((((10 - cost 1) - cost 1) - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1549 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [10]) 9 10 ((((35 - width true 1) - width true 1) - width true 3) - width true 10) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 10) ((((10 - cost 1) - cost 1) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1550 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [11]) 9 11 ((((35 - width true 1) - width true 1) - width true 3) - width true 11) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 11) ((((10 - cost 1) - cost 1) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1551 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [12]) 9 12 ((((35 - width true 1) - width true 1) - width true 3) - width true 12) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 12) ((((10 - cost 1) - cost 1) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1552 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [13]) 9 13 ((((35 - width true 1) - width true 1) - width true 3) - width true 13) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 13) ((((10 - cost 1) - cost 1) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1553 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [14]) 9 14 ((((35 - width true 1) - width true 1) - width true 3) - width true 14) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 14) ((((10 - cost 1) - cost 1) - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1554 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [15]) 9 15 ((((35 - width true 1) - width true 1) - width true 3) - width true 15) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 15) ((((10 - cost 1) - cost 1) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1555 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [16]) 9 16 ((((35 - width true 1) - width true 1) - width true 3) - width true 16) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 16) ((((10 - cost 1) - cost 1) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1556 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [17]) 9 17 ((((35 - width true 1) - width true 1) - width true 3) - width true 17) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 17) ((((10 - cost 1) - cost 1) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1557 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [18]) 9 18 ((((35 - width true 1) - width true 1) - width true 3) - width true 18) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 18) ((((10 - cost 1) - cost 1) - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1558 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [19]) 9 19 ((((35 - width true 1) - width true 1) - width true 3) - width true 19) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 19) ((((10 - cost 1) - cost 1) - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1559 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [20]) 9 20 ((((35 - width true 1) - width true 1) - width true 3) - width true 20) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 20) ((((10 - cost 1) - cost 1) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1560 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [21]) 9 21 ((((35 - width true 1) - width true 1) - width true 3) - width true 21) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 21) ((((10 - cost 1) - cost 1) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1561 : checkFrom true (((([] ++ [1]) ++ [1]) ++ [3]) ++ [22]) 9 22 ((((35 - width true 1) - width true 1) - width true 3) - width true 22) ((((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) - isAnchor 22) ((((10 - cost 1) - cost 1) - cost 3) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1541 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [3]) 10 3 (((35 - width true 1) - width true 1) - width true 3) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) (((10 - cost 1) - cost 1) - cost 3) = true :=
  checkFrom_split true ((([] ++ [1]) ++ [1]) ++ [3]) 9 3 (((35 - width true 1) - width true 1) - width true 3) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 3) (((10 - cost 1) - cost 1) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1542
      · exact chk1543
      · exact chk1544
      · exact chk1545
      · exact chk1546
      · exact chk1547
      · exact chk1548
      · exact chk1549
      · exact chk1550
      · exact chk1551
      · exact chk1552
      · exact chk1553
      · exact chk1554
      · exact chk1555
      · exact chk1556
      · exact chk1557
      · exact chk1558
      · exact chk1559
      · exact chk1560
      · exact chk1561
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1562 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [4]) 10 4 (((35 - width true 1) - width true 1) - width true 4) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 4) (((10 - cost 1) - cost 1) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1563 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [5]) 10 5 (((35 - width true 1) - width true 1) - width true 5) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 5) (((10 - cost 1) - cost 1) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1564 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [6]) 10 6 (((35 - width true 1) - width true 1) - width true 6) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 6) (((10 - cost 1) - cost 1) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1565 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [7]) 10 7 (((35 - width true 1) - width true 1) - width true 7) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 7) (((10 - cost 1) - cost 1) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1566 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [8]) 10 8 (((35 - width true 1) - width true 1) - width true 8) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 8) (((10 - cost 1) - cost 1) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1567 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [9]) 10 9 (((35 - width true 1) - width true 1) - width true 9) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 9) (((10 - cost 1) - cost 1) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1568 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [10]) 10 10 (((35 - width true 1) - width true 1) - width true 10) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 10) (((10 - cost 1) - cost 1) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1569 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [11]) 10 11 (((35 - width true 1) - width true 1) - width true 11) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 11) (((10 - cost 1) - cost 1) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1570 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [12]) 10 12 (((35 - width true 1) - width true 1) - width true 12) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 12) (((10 - cost 1) - cost 1) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1571 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [13]) 10 13 (((35 - width true 1) - width true 1) - width true 13) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 13) (((10 - cost 1) - cost 1) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1572 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [14]) 10 14 (((35 - width true 1) - width true 1) - width true 14) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 14) (((10 - cost 1) - cost 1) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1573 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [15]) 10 15 (((35 - width true 1) - width true 1) - width true 15) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 15) (((10 - cost 1) - cost 1) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1574 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [16]) 10 16 (((35 - width true 1) - width true 1) - width true 16) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 16) (((10 - cost 1) - cost 1) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1575 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [17]) 10 17 (((35 - width true 1) - width true 1) - width true 17) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 17) (((10 - cost 1) - cost 1) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1576 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [18]) 10 18 (((35 - width true 1) - width true 1) - width true 18) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 18) (((10 - cost 1) - cost 1) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1577 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [19]) 10 19 (((35 - width true 1) - width true 1) - width true 19) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 19) (((10 - cost 1) - cost 1) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1578 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [20]) 10 20 (((35 - width true 1) - width true 1) - width true 20) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 20) (((10 - cost 1) - cost 1) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1579 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [21]) 10 21 (((35 - width true 1) - width true 1) - width true 21) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 21) (((10 - cost 1) - cost 1) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1580 : checkFrom true ((([] ++ [1]) ++ [1]) ++ [22]) 10 22 (((35 - width true 1) - width true 1) - width true 22) (((7 - isAnchor 1) - isAnchor 1) - isAnchor 22) (((10 - cost 1) - cost 1) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1258 : checkFrom true (([] ++ [1]) ++ [1]) 11 1 ((35 - width true 1) - width true 1) ((7 - isAnchor 1) - isAnchor 1) ((10 - cost 1) - cost 1) = true :=
  checkFrom_split true (([] ++ [1]) ++ [1]) 10 1 ((35 - width true 1) - width true 1) ((7 - isAnchor 1) - isAnchor 1) ((10 - cost 1) - cost 1) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1259
      · exact chk1449
      · exact chk1541
      · exact chk1562
      · exact chk1563
      · exact chk1564
      · exact chk1565
      · exact chk1566
      · exact chk1567
      · exact chk1568
      · exact chk1569
      · exact chk1570
      · exact chk1571
      · exact chk1572
      · exact chk1573
      · exact chk1574
      · exact chk1575
      · exact chk1576
      · exact chk1577
      · exact chk1578
      · exact chk1579
      · exact chk1580
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1584 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [2]) 8 2 (((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 2) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 2) (((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1586 : checkFrom true (((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [3]) ++ [7]) 7 7 ((((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 3) - width true 7) ((((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 7) ((((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1587 : checkFrom true (((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [3]) ++ [9]) 7 9 ((((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 3) - width true 9) ((((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 9) ((((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1588 : checkFrom true (((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [3]) ++ [13]) 7 13 ((((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 3) - width true 13) ((((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 13) ((((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1589 : checkFrom true (((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [3]) ++ [14]) 7 14 ((((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 3) - width true 14) ((((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 14) ((((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1590 : checkFrom true (((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [3]) ++ [18]) 7 18 ((((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 3) - width true 18) ((((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 18) ((((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1591 : checkFrom true (((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [3]) ++ [21]) 7 21 ((((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 3) - width true 21) ((((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 21) ((((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 3) - cost 21) = true :=
  checkFrom_split true (((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [3]) ++ [21]) 6 21 ((((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 3) - width true 21) ((((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 21) ((((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 3) - cost 21) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 21 ∨ k = 22 by omega) with rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1592 : checkFrom true (((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [3]) ++ [22]) 7 22 ((((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 3) - width true 22) ((((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 22) ((((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 3) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1585 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [3]) 8 3 (((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 3) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) (((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 3) = true :=
  checkFrom_split true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [3]) 7 3 (((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 3) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) (((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1586
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1587
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1588
      · exact chk1589
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1590
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1591
      · exact chk1592
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1593 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [4]) 8 4 (((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 4) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 4) (((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1594 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [5]) 8 5 (((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 5) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 5) (((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1595 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [6]) 8 6 (((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 6) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 6) (((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1597 : checkFrom true (((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [7]) ++ [7]) 7 7 ((((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 7) - width true 7) ((((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 7) ((((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 7) - cost 7) = true :=
  checkFrom_split true (((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [7]) ++ [7]) 6 7 ((((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 7) - width true 7) ((((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 7) ((((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 7) - cost 7) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1598 : checkFrom true (((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [7]) ++ [9]) 7 9 ((((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 7) - width true 9) ((((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 9) ((((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 7) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1599 : checkFrom true (((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [7]) ++ [12]) 7 12 ((((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 7) - width true 12) ((((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 12) ((((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 7) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1600 : checkFrom true (((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [7]) ++ [13]) 7 13 ((((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 7) - width true 13) ((((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 13) ((((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 7) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1601 : checkFrom true (((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [7]) ++ [14]) 7 14 ((((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 7) - width true 14) ((((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 14) ((((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 7) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1602 : checkFrom true (((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [7]) ++ [16]) 7 16 ((((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 7) - width true 16) ((((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 16) ((((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 7) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1596 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [7]) 8 7 (((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 7) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 7) (((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 7) = true :=
  checkFrom_split true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [7]) 7 7 (((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 7) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 7) (((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 7) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1597
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1598
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1599
      · exact chk1600
      · exact chk1601
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1602
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1603 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [9]) 8 9 (((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 9) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 9) (((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1604 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [11]) 8 11 (((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 11) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 11) (((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1605 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [12]) 8 12 (((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 12) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 12) (((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1606 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [13]) 8 13 (((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 13) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 13) (((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1607 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [14]) 8 14 (((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 14) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 14) (((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1608 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [15]) 8 15 (((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 15) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 15) (((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1609 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [16]) 8 16 (((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 16) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 16) (((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1610 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [18]) 8 18 (((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 18) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 18) (((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1611 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [20]) 8 20 (((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 20) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 20) (((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1612 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [21]) 8 21 (((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 21) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 21) (((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1613 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) ++ [22]) 8 22 (((((35 - width true 1) - width true 2) - width true 2) - width true 2) - width true 22) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 22) (((((10 - cost 1) - cost 2) - cost 2) - cost 2) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1583 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) 9 2 ((((35 - width true 1) - width true 2) - width true 2) - width true 2) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) ((((10 - cost 1) - cost 2) - cost 2) - cost 2) = true :=
  checkFrom_split true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [2]) 8 2 ((((35 - width true 1) - width true 2) - width true 2) - width true 2) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 2) ((((10 - cost 1) - cost 2) - cost 2) - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1584
      · exact chk1585
      · exact chk1593
      · exact chk1594
      · exact chk1595
      · exact chk1596
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1603
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1604
      · exact chk1605
      · exact chk1606
      · exact chk1607
      · exact chk1608
      · exact chk1609
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1610
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1611
      · exact chk1612
      · exact chk1613
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1614 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [3]) 9 3 ((((35 - width true 1) - width true 2) - width true 2) - width true 3) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 3) ((((10 - cost 1) - cost 2) - cost 2) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1615 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [4]) 9 4 ((((35 - width true 1) - width true 2) - width true 2) - width true 4) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 4) ((((10 - cost 1) - cost 2) - cost 2) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1616 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [5]) 9 5 ((((35 - width true 1) - width true 2) - width true 2) - width true 5) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 5) ((((10 - cost 1) - cost 2) - cost 2) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1617 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [6]) 9 6 ((((35 - width true 1) - width true 2) - width true 2) - width true 6) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 6) ((((10 - cost 1) - cost 2) - cost 2) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1619 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [7]) ++ [7]) 8 7 (((((35 - width true 1) - width true 2) - width true 2) - width true 7) - width true 7) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 7) (((((10 - cost 1) - cost 2) - cost 2) - cost 7) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1620 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [7]) ++ [8]) 8 8 (((((35 - width true 1) - width true 2) - width true 2) - width true 7) - width true 8) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 8) (((((10 - cost 1) - cost 2) - cost 2) - cost 7) - cost 8) = true :=
  checkFrom_split true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [7]) ++ [8]) 7 8 (((((35 - width true 1) - width true 2) - width true 2) - width true 7) - width true 8) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 8) (((((10 - cost 1) - cost 2) - cost 2) - cost 7) - cost 8) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1621 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [7]) ++ [9]) 8 9 (((((35 - width true 1) - width true 2) - width true 2) - width true 7) - width true 9) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 9) (((((10 - cost 1) - cost 2) - cost 2) - cost 7) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1622 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [7]) ++ [10]) 8 10 (((((35 - width true 1) - width true 2) - width true 2) - width true 7) - width true 10) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 10) (((((10 - cost 1) - cost 2) - cost 2) - cost 7) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1623 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [7]) ++ [11]) 8 11 (((((35 - width true 1) - width true 2) - width true 2) - width true 7) - width true 11) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 11) (((((10 - cost 1) - cost 2) - cost 2) - cost 7) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1624 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [7]) ++ [12]) 8 12 (((((35 - width true 1) - width true 2) - width true 2) - width true 7) - width true 12) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 12) (((((10 - cost 1) - cost 2) - cost 2) - cost 7) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1625 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [7]) ++ [13]) 8 13 (((((35 - width true 1) - width true 2) - width true 2) - width true 7) - width true 13) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 13) (((((10 - cost 1) - cost 2) - cost 2) - cost 7) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1626 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [7]) ++ [14]) 8 14 (((((35 - width true 1) - width true 2) - width true 2) - width true 7) - width true 14) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 14) (((((10 - cost 1) - cost 2) - cost 2) - cost 7) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1627 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [7]) ++ [15]) 8 15 (((((35 - width true 1) - width true 2) - width true 2) - width true 7) - width true 15) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 15) (((((10 - cost 1) - cost 2) - cost 2) - cost 7) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1628 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [7]) ++ [16]) 8 16 (((((35 - width true 1) - width true 2) - width true 2) - width true 7) - width true 16) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 16) (((((10 - cost 1) - cost 2) - cost 2) - cost 7) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1618 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [7]) 9 7 ((((35 - width true 1) - width true 2) - width true 2) - width true 7) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 7) ((((10 - cost 1) - cost 2) - cost 2) - cost 7) = true :=
  checkFrom_split true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [7]) 8 7 ((((35 - width true 1) - width true 2) - width true 2) - width true 7) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 7) ((((10 - cost 1) - cost 2) - cost 2) - cost 7) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1619
      · exact chk1620
      · exact chk1621
      · exact chk1622
      · exact chk1623
      · exact chk1624
      · exact chk1625
      · exact chk1626
      · exact chk1627
      · exact chk1628
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1630 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [8]) ++ [9]) 8 9 (((((35 - width true 1) - width true 2) - width true 2) - width true 8) - width true 9) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 8) - isAnchor 9) (((((10 - cost 1) - cost 2) - cost 2) - cost 8) - cost 9) = true :=
  checkFrom_split true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [8]) ++ [9]) 7 9 (((((35 - width true 1) - width true 2) - width true 2) - width true 8) - width true 9) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 8) - isAnchor 9) (((((10 - cost 1) - cost 2) - cost 2) - cost 8) - cost 9) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1631 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [8]) ++ [13]) 8 13 (((((35 - width true 1) - width true 2) - width true 2) - width true 8) - width true 13) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 8) - isAnchor 13) (((((10 - cost 1) - cost 2) - cost 2) - cost 8) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1632 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [2]) ++ [8]) ++ [14]) 8 14 (((((35 - width true 1) - width true 2) - width true 2) - width true 8) - width true 14) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 8) - isAnchor 14) (((((10 - cost 1) - cost 2) - cost 2) - cost 8) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1629 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [8]) 9 8 ((((35 - width true 1) - width true 2) - width true 2) - width true 8) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 8) ((((10 - cost 1) - cost 2) - cost 2) - cost 8) = true :=
  checkFrom_split true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [8]) 8 8 ((((35 - width true 1) - width true 2) - width true 2) - width true 8) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 8) ((((10 - cost 1) - cost 2) - cost 2) - cost 8) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1630
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1631
      · exact chk1632
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1633 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [9]) 9 9 ((((35 - width true 1) - width true 2) - width true 2) - width true 9) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 9) ((((10 - cost 1) - cost 2) - cost 2) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1634 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [10]) 9 10 ((((35 - width true 1) - width true 2) - width true 2) - width true 10) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 10) ((((10 - cost 1) - cost 2) - cost 2) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1635 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [11]) 9 11 ((((35 - width true 1) - width true 2) - width true 2) - width true 11) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 11) ((((10 - cost 1) - cost 2) - cost 2) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1636 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [12]) 9 12 ((((35 - width true 1) - width true 2) - width true 2) - width true 12) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 12) ((((10 - cost 1) - cost 2) - cost 2) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1637 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [13]) 9 13 ((((35 - width true 1) - width true 2) - width true 2) - width true 13) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 13) ((((10 - cost 1) - cost 2) - cost 2) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1638 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [14]) 9 14 ((((35 - width true 1) - width true 2) - width true 2) - width true 14) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 14) ((((10 - cost 1) - cost 2) - cost 2) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1639 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [15]) 9 15 ((((35 - width true 1) - width true 2) - width true 2) - width true 15) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 15) ((((10 - cost 1) - cost 2) - cost 2) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1640 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [16]) 9 16 ((((35 - width true 1) - width true 2) - width true 2) - width true 16) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 16) ((((10 - cost 1) - cost 2) - cost 2) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1641 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [17]) 9 17 ((((35 - width true 1) - width true 2) - width true 2) - width true 17) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 17) ((((10 - cost 1) - cost 2) - cost 2) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1642 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [18]) 9 18 ((((35 - width true 1) - width true 2) - width true 2) - width true 18) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 18) ((((10 - cost 1) - cost 2) - cost 2) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1643 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [19]) 9 19 ((((35 - width true 1) - width true 2) - width true 2) - width true 19) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 19) ((((10 - cost 1) - cost 2) - cost 2) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1644 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [20]) 9 20 ((((35 - width true 1) - width true 2) - width true 2) - width true 20) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 20) ((((10 - cost 1) - cost 2) - cost 2) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1645 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [21]) 9 21 ((((35 - width true 1) - width true 2) - width true 2) - width true 21) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 21) ((((10 - cost 1) - cost 2) - cost 2) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1646 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [2]) ++ [22]) 9 22 ((((35 - width true 1) - width true 2) - width true 2) - width true 22) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) - isAnchor 22) ((((10 - cost 1) - cost 2) - cost 2) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1582 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [2]) 10 2 (((35 - width true 1) - width true 2) - width true 2) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) (((10 - cost 1) - cost 2) - cost 2) = true :=
  checkFrom_split true ((([] ++ [1]) ++ [2]) ++ [2]) 9 2 (((35 - width true 1) - width true 2) - width true 2) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 2) (((10 - cost 1) - cost 2) - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1583
      · exact chk1614
      · exact chk1615
      · exact chk1616
      · exact chk1617
      · exact chk1618
      · exact chk1629
      · exact chk1633
      · exact chk1634
      · exact chk1635
      · exact chk1636
      · exact chk1637
      · exact chk1638
      · exact chk1639
      · exact chk1640
      · exact chk1641
      · exact chk1642
      · exact chk1643
      · exact chk1644
      · exact chk1645
      · exact chk1646
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1649 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [3]) 8 3 (((((35 - width true 1) - width true 2) - width true 3) - width true 3) - width true 3) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 3) (((((10 - cost 1) - cost 2) - cost 3) - cost 3) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1650 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [4]) 8 4 (((((35 - width true 1) - width true 2) - width true 3) - width true 3) - width true 4) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 4) (((((10 - cost 1) - cost 2) - cost 3) - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1651 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [5]) 8 5 (((((35 - width true 1) - width true 2) - width true 3) - width true 3) - width true 5) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 5) (((((10 - cost 1) - cost 2) - cost 3) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1652 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [6]) 8 6 (((((35 - width true 1) - width true 2) - width true 3) - width true 3) - width true 6) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 6) (((((10 - cost 1) - cost 2) - cost 3) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1653 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [7]) 8 7 (((((35 - width true 1) - width true 2) - width true 3) - width true 3) - width true 7) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 7) (((((10 - cost 1) - cost 2) - cost 3) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1654 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [9]) 8 9 (((((35 - width true 1) - width true 2) - width true 3) - width true 3) - width true 9) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 9) (((((10 - cost 1) - cost 2) - cost 3) - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1655 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [10]) 8 10 (((((35 - width true 1) - width true 2) - width true 3) - width true 3) - width true 10) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 10) (((((10 - cost 1) - cost 2) - cost 3) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1656 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [11]) 8 11 (((((35 - width true 1) - width true 2) - width true 3) - width true 3) - width true 11) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 11) (((((10 - cost 1) - cost 2) - cost 3) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1657 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [12]) 8 12 (((((35 - width true 1) - width true 2) - width true 3) - width true 3) - width true 12) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 12) (((((10 - cost 1) - cost 2) - cost 3) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1658 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [13]) 8 13 (((((35 - width true 1) - width true 2) - width true 3) - width true 3) - width true 13) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 13) (((((10 - cost 1) - cost 2) - cost 3) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1659 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [14]) 8 14 (((((35 - width true 1) - width true 2) - width true 3) - width true 3) - width true 14) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 14) (((((10 - cost 1) - cost 2) - cost 3) - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1660 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [15]) 8 15 (((((35 - width true 1) - width true 2) - width true 3) - width true 3) - width true 15) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 15) (((((10 - cost 1) - cost 2) - cost 3) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1661 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [16]) 8 16 (((((35 - width true 1) - width true 2) - width true 3) - width true 3) - width true 16) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 16) (((((10 - cost 1) - cost 2) - cost 3) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1662 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [17]) 8 17 (((((35 - width true 1) - width true 2) - width true 3) - width true 3) - width true 17) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 17) (((((10 - cost 1) - cost 2) - cost 3) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1663 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [18]) 8 18 (((((35 - width true 1) - width true 2) - width true 3) - width true 3) - width true 18) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 18) (((((10 - cost 1) - cost 2) - cost 3) - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1664 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [20]) 8 20 (((((35 - width true 1) - width true 2) - width true 3) - width true 3) - width true 20) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 20) (((((10 - cost 1) - cost 2) - cost 3) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1665 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [21]) 8 21 (((((35 - width true 1) - width true 2) - width true 3) - width true 3) - width true 21) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 21) (((((10 - cost 1) - cost 2) - cost 3) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1666 : checkFrom true ((((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) ++ [22]) 8 22 (((((35 - width true 1) - width true 2) - width true 3) - width true 3) - width true 22) (((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 22) (((((10 - cost 1) - cost 2) - cost 3) - cost 3) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1648 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) 9 3 ((((35 - width true 1) - width true 2) - width true 3) - width true 3) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 3) ((((10 - cost 1) - cost 2) - cost 3) - cost 3) = true :=
  checkFrom_split true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [3]) 8 3 ((((35 - width true 1) - width true 2) - width true 3) - width true 3) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 3) ((((10 - cost 1) - cost 2) - cost 3) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1649
      · exact chk1650
      · exact chk1651
      · exact chk1652
      · exact chk1653
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1654
      · exact chk1655
      · exact chk1656
      · exact chk1657
      · exact chk1658
      · exact chk1659
      · exact chk1660
      · exact chk1661
      · exact chk1662
      · exact chk1663
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1664
      · exact chk1665
      · exact chk1666
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1667 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [4]) 9 4 ((((35 - width true 1) - width true 2) - width true 3) - width true 4) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 4) ((((10 - cost 1) - cost 2) - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1668 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [5]) 9 5 ((((35 - width true 1) - width true 2) - width true 3) - width true 5) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 5) ((((10 - cost 1) - cost 2) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1669 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [6]) 9 6 ((((35 - width true 1) - width true 2) - width true 3) - width true 6) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 6) ((((10 - cost 1) - cost 2) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1670 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [7]) 9 7 ((((35 - width true 1) - width true 2) - width true 3) - width true 7) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 7) ((((10 - cost 1) - cost 2) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1671 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [8]) 9 8 ((((35 - width true 1) - width true 2) - width true 3) - width true 8) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 8) ((((10 - cost 1) - cost 2) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1672 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [9]) 9 9 ((((35 - width true 1) - width true 2) - width true 3) - width true 9) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 9) ((((10 - cost 1) - cost 2) - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1673 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [10]) 9 10 ((((35 - width true 1) - width true 2) - width true 3) - width true 10) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 10) ((((10 - cost 1) - cost 2) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1674 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [11]) 9 11 ((((35 - width true 1) - width true 2) - width true 3) - width true 11) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 11) ((((10 - cost 1) - cost 2) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1675 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [12]) 9 12 ((((35 - width true 1) - width true 2) - width true 3) - width true 12) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 12) ((((10 - cost 1) - cost 2) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1676 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [13]) 9 13 ((((35 - width true 1) - width true 2) - width true 3) - width true 13) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 13) ((((10 - cost 1) - cost 2) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1677 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [14]) 9 14 ((((35 - width true 1) - width true 2) - width true 3) - width true 14) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 14) ((((10 - cost 1) - cost 2) - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1678 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [15]) 9 15 ((((35 - width true 1) - width true 2) - width true 3) - width true 15) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 15) ((((10 - cost 1) - cost 2) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1679 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [16]) 9 16 ((((35 - width true 1) - width true 2) - width true 3) - width true 16) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 16) ((((10 - cost 1) - cost 2) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1680 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [17]) 9 17 ((((35 - width true 1) - width true 2) - width true 3) - width true 17) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 17) ((((10 - cost 1) - cost 2) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1681 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [18]) 9 18 ((((35 - width true 1) - width true 2) - width true 3) - width true 18) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 18) ((((10 - cost 1) - cost 2) - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1682 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [19]) 9 19 ((((35 - width true 1) - width true 2) - width true 3) - width true 19) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 19) ((((10 - cost 1) - cost 2) - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1683 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [20]) 9 20 ((((35 - width true 1) - width true 2) - width true 3) - width true 20) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 20) ((((10 - cost 1) - cost 2) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1684 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [21]) 9 21 ((((35 - width true 1) - width true 2) - width true 3) - width true 21) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 21) ((((10 - cost 1) - cost 2) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1685 : checkFrom true (((([] ++ [1]) ++ [2]) ++ [3]) ++ [22]) 9 22 ((((35 - width true 1) - width true 2) - width true 3) - width true 22) ((((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) - isAnchor 22) ((((10 - cost 1) - cost 2) - cost 3) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1647 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [3]) 10 3 (((35 - width true 1) - width true 2) - width true 3) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) (((10 - cost 1) - cost 2) - cost 3) = true :=
  checkFrom_split true ((([] ++ [1]) ++ [2]) ++ [3]) 9 3 (((35 - width true 1) - width true 2) - width true 3) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 3) (((10 - cost 1) - cost 2) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1648
      · exact chk1667
      · exact chk1668
      · exact chk1669
      · exact chk1670
      · exact chk1671
      · exact chk1672
      · exact chk1673
      · exact chk1674
      · exact chk1675
      · exact chk1676
      · exact chk1677
      · exact chk1678
      · exact chk1679
      · exact chk1680
      · exact chk1681
      · exact chk1682
      · exact chk1683
      · exact chk1684
      · exact chk1685
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1686 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [4]) 10 4 (((35 - width true 1) - width true 2) - width true 4) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 4) (((10 - cost 1) - cost 2) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1687 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [5]) 10 5 (((35 - width true 1) - width true 2) - width true 5) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 5) (((10 - cost 1) - cost 2) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1688 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [6]) 10 6 (((35 - width true 1) - width true 2) - width true 6) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 6) (((10 - cost 1) - cost 2) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1689 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [7]) 10 7 (((35 - width true 1) - width true 2) - width true 7) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 7) (((10 - cost 1) - cost 2) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1690 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [8]) 10 8 (((35 - width true 1) - width true 2) - width true 8) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 8) (((10 - cost 1) - cost 2) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1691 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [9]) 10 9 (((35 - width true 1) - width true 2) - width true 9) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 9) (((10 - cost 1) - cost 2) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1692 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [10]) 10 10 (((35 - width true 1) - width true 2) - width true 10) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 10) (((10 - cost 1) - cost 2) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1693 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [11]) 10 11 (((35 - width true 1) - width true 2) - width true 11) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 11) (((10 - cost 1) - cost 2) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1694 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [12]) 10 12 (((35 - width true 1) - width true 2) - width true 12) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 12) (((10 - cost 1) - cost 2) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1695 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [13]) 10 13 (((35 - width true 1) - width true 2) - width true 13) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 13) (((10 - cost 1) - cost 2) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1696 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [14]) 10 14 (((35 - width true 1) - width true 2) - width true 14) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 14) (((10 - cost 1) - cost 2) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1697 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [15]) 10 15 (((35 - width true 1) - width true 2) - width true 15) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 15) (((10 - cost 1) - cost 2) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1698 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [16]) 10 16 (((35 - width true 1) - width true 2) - width true 16) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 16) (((10 - cost 1) - cost 2) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1699 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [17]) 10 17 (((35 - width true 1) - width true 2) - width true 17) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 17) (((10 - cost 1) - cost 2) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1700 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [18]) 10 18 (((35 - width true 1) - width true 2) - width true 18) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 18) (((10 - cost 1) - cost 2) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1701 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [19]) 10 19 (((35 - width true 1) - width true 2) - width true 19) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 19) (((10 - cost 1) - cost 2) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1702 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [20]) 10 20 (((35 - width true 1) - width true 2) - width true 20) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 20) (((10 - cost 1) - cost 2) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1703 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [21]) 10 21 (((35 - width true 1) - width true 2) - width true 21) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 21) (((10 - cost 1) - cost 2) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1704 : checkFrom true ((([] ++ [1]) ++ [2]) ++ [22]) 10 22 (((35 - width true 1) - width true 2) - width true 22) (((7 - isAnchor 1) - isAnchor 2) - isAnchor 22) (((10 - cost 1) - cost 2) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1581 : checkFrom true (([] ++ [1]) ++ [2]) 11 2 ((35 - width true 1) - width true 2) ((7 - isAnchor 1) - isAnchor 2) ((10 - cost 1) - cost 2) = true :=
  checkFrom_split true (([] ++ [1]) ++ [2]) 10 2 ((35 - width true 1) - width true 2) ((7 - isAnchor 1) - isAnchor 2) ((10 - cost 1) - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1582
      · exact chk1647
      · exact chk1686
      · exact chk1687
      · exact chk1688
      · exact chk1689
      · exact chk1690
      · exact chk1691
      · exact chk1692
      · exact chk1693
      · exact chk1694
      · exact chk1695
      · exact chk1696
      · exact chk1697
      · exact chk1698
      · exact chk1699
      · exact chk1700
      · exact chk1701
      · exact chk1702
      · exact chk1703
      · exact chk1704
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1707 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [3]) 9 3 ((((35 - width true 1) - width true 3) - width true 3) - width true 3) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 3) ((((10 - cost 1) - cost 3) - cost 3) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1708 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [4]) 9 4 ((((35 - width true 1) - width true 3) - width true 3) - width true 4) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 4) ((((10 - cost 1) - cost 3) - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1709 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [5]) 9 5 ((((35 - width true 1) - width true 3) - width true 3) - width true 5) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 5) ((((10 - cost 1) - cost 3) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1710 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [6]) 9 6 ((((35 - width true 1) - width true 3) - width true 3) - width true 6) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 6) ((((10 - cost 1) - cost 3) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1711 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [7]) 9 7 ((((35 - width true 1) - width true 3) - width true 3) - width true 7) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 7) ((((10 - cost 1) - cost 3) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1712 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [8]) 9 8 ((((35 - width true 1) - width true 3) - width true 3) - width true 8) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 8) ((((10 - cost 1) - cost 3) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1713 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [9]) 9 9 ((((35 - width true 1) - width true 3) - width true 3) - width true 9) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 9) ((((10 - cost 1) - cost 3) - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1714 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [10]) 9 10 ((((35 - width true 1) - width true 3) - width true 3) - width true 10) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 10) ((((10 - cost 1) - cost 3) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1715 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [11]) 9 11 ((((35 - width true 1) - width true 3) - width true 3) - width true 11) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 11) ((((10 - cost 1) - cost 3) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1716 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [12]) 9 12 ((((35 - width true 1) - width true 3) - width true 3) - width true 12) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 12) ((((10 - cost 1) - cost 3) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1717 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [13]) 9 13 ((((35 - width true 1) - width true 3) - width true 3) - width true 13) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 13) ((((10 - cost 1) - cost 3) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1718 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [14]) 9 14 ((((35 - width true 1) - width true 3) - width true 3) - width true 14) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 14) ((((10 - cost 1) - cost 3) - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1719 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [15]) 9 15 ((((35 - width true 1) - width true 3) - width true 3) - width true 15) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 15) ((((10 - cost 1) - cost 3) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1720 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [16]) 9 16 ((((35 - width true 1) - width true 3) - width true 3) - width true 16) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 16) ((((10 - cost 1) - cost 3) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1721 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [17]) 9 17 ((((35 - width true 1) - width true 3) - width true 3) - width true 17) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 17) ((((10 - cost 1) - cost 3) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1722 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [18]) 9 18 ((((35 - width true 1) - width true 3) - width true 3) - width true 18) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 18) ((((10 - cost 1) - cost 3) - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1723 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [19]) 9 19 ((((35 - width true 1) - width true 3) - width true 3) - width true 19) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 19) ((((10 - cost 1) - cost 3) - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1724 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [20]) 9 20 ((((35 - width true 1) - width true 3) - width true 3) - width true 20) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 20) ((((10 - cost 1) - cost 3) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1725 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [21]) 9 21 ((((35 - width true 1) - width true 3) - width true 3) - width true 21) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 21) ((((10 - cost 1) - cost 3) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1726 : checkFrom true (((([] ++ [1]) ++ [3]) ++ [3]) ++ [22]) 9 22 ((((35 - width true 1) - width true 3) - width true 3) - width true 22) ((((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) - isAnchor 22) ((((10 - cost 1) - cost 3) - cost 3) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1706 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [3]) 10 3 (((35 - width true 1) - width true 3) - width true 3) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) (((10 - cost 1) - cost 3) - cost 3) = true :=
  checkFrom_split true ((([] ++ [1]) ++ [3]) ++ [3]) 9 3 (((35 - width true 1) - width true 3) - width true 3) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 3) (((10 - cost 1) - cost 3) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1707
      · exact chk1708
      · exact chk1709
      · exact chk1710
      · exact chk1711
      · exact chk1712
      · exact chk1713
      · exact chk1714
      · exact chk1715
      · exact chk1716
      · exact chk1717
      · exact chk1718
      · exact chk1719
      · exact chk1720
      · exact chk1721
      · exact chk1722
      · exact chk1723
      · exact chk1724
      · exact chk1725
      · exact chk1726
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1727 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [4]) 10 4 (((35 - width true 1) - width true 3) - width true 4) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 4) (((10 - cost 1) - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1728 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [5]) 10 5 (((35 - width true 1) - width true 3) - width true 5) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 5) (((10 - cost 1) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1729 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [6]) 10 6 (((35 - width true 1) - width true 3) - width true 6) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 6) (((10 - cost 1) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1730 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [7]) 10 7 (((35 - width true 1) - width true 3) - width true 7) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 7) (((10 - cost 1) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1731 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [8]) 10 8 (((35 - width true 1) - width true 3) - width true 8) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 8) (((10 - cost 1) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1732 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [9]) 10 9 (((35 - width true 1) - width true 3) - width true 9) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 9) (((10 - cost 1) - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1733 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [10]) 10 10 (((35 - width true 1) - width true 3) - width true 10) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 10) (((10 - cost 1) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1734 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [11]) 10 11 (((35 - width true 1) - width true 3) - width true 11) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 11) (((10 - cost 1) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1735 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [12]) 10 12 (((35 - width true 1) - width true 3) - width true 12) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 12) (((10 - cost 1) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1736 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [13]) 10 13 (((35 - width true 1) - width true 3) - width true 13) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 13) (((10 - cost 1) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1737 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [14]) 10 14 (((35 - width true 1) - width true 3) - width true 14) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 14) (((10 - cost 1) - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1738 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [15]) 10 15 (((35 - width true 1) - width true 3) - width true 15) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 15) (((10 - cost 1) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1739 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [16]) 10 16 (((35 - width true 1) - width true 3) - width true 16) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 16) (((10 - cost 1) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1740 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [17]) 10 17 (((35 - width true 1) - width true 3) - width true 17) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 17) (((10 - cost 1) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1741 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [18]) 10 18 (((35 - width true 1) - width true 3) - width true 18) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 18) (((10 - cost 1) - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1742 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [19]) 10 19 (((35 - width true 1) - width true 3) - width true 19) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 19) (((10 - cost 1) - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1743 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [20]) 10 20 (((35 - width true 1) - width true 3) - width true 20) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 20) (((10 - cost 1) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1744 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [21]) 10 21 (((35 - width true 1) - width true 3) - width true 21) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 21) (((10 - cost 1) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1745 : checkFrom true ((([] ++ [1]) ++ [3]) ++ [22]) 10 22 (((35 - width true 1) - width true 3) - width true 22) (((7 - isAnchor 1) - isAnchor 3) - isAnchor 22) (((10 - cost 1) - cost 3) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1705 : checkFrom true (([] ++ [1]) ++ [3]) 11 3 ((35 - width true 1) - width true 3) ((7 - isAnchor 1) - isAnchor 3) ((10 - cost 1) - cost 3) = true :=
  checkFrom_split true (([] ++ [1]) ++ [3]) 10 3 ((35 - width true 1) - width true 3) ((7 - isAnchor 1) - isAnchor 3) ((10 - cost 1) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1706
      · exact chk1727
      · exact chk1728
      · exact chk1729
      · exact chk1730
      · exact chk1731
      · exact chk1732
      · exact chk1733
      · exact chk1734
      · exact chk1735
      · exact chk1736
      · exact chk1737
      · exact chk1738
      · exact chk1739
      · exact chk1740
      · exact chk1741
      · exact chk1742
      · exact chk1743
      · exact chk1744
      · exact chk1745
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1746 : checkFrom true (([] ++ [1]) ++ [4]) 11 4 ((35 - width true 1) - width true 4) ((7 - isAnchor 1) - isAnchor 4) ((10 - cost 1) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1747 : checkFrom true (([] ++ [1]) ++ [5]) 11 5 ((35 - width true 1) - width true 5) ((7 - isAnchor 1) - isAnchor 5) ((10 - cost 1) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1748 : checkFrom true (([] ++ [1]) ++ [6]) 11 6 ((35 - width true 1) - width true 6) ((7 - isAnchor 1) - isAnchor 6) ((10 - cost 1) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1749 : checkFrom true (([] ++ [1]) ++ [7]) 11 7 ((35 - width true 1) - width true 7) ((7 - isAnchor 1) - isAnchor 7) ((10 - cost 1) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1750 : checkFrom true (([] ++ [1]) ++ [8]) 11 8 ((35 - width true 1) - width true 8) ((7 - isAnchor 1) - isAnchor 8) ((10 - cost 1) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1751 : checkFrom true (([] ++ [1]) ++ [9]) 11 9 ((35 - width true 1) - width true 9) ((7 - isAnchor 1) - isAnchor 9) ((10 - cost 1) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1752 : checkFrom true (([] ++ [1]) ++ [10]) 11 10 ((35 - width true 1) - width true 10) ((7 - isAnchor 1) - isAnchor 10) ((10 - cost 1) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1753 : checkFrom true (([] ++ [1]) ++ [11]) 11 11 ((35 - width true 1) - width true 11) ((7 - isAnchor 1) - isAnchor 11) ((10 - cost 1) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1754 : checkFrom true (([] ++ [1]) ++ [12]) 11 12 ((35 - width true 1) - width true 12) ((7 - isAnchor 1) - isAnchor 12) ((10 - cost 1) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1755 : checkFrom true (([] ++ [1]) ++ [13]) 11 13 ((35 - width true 1) - width true 13) ((7 - isAnchor 1) - isAnchor 13) ((10 - cost 1) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1756 : checkFrom true (([] ++ [1]) ++ [14]) 11 14 ((35 - width true 1) - width true 14) ((7 - isAnchor 1) - isAnchor 14) ((10 - cost 1) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1757 : checkFrom true (([] ++ [1]) ++ [15]) 11 15 ((35 - width true 1) - width true 15) ((7 - isAnchor 1) - isAnchor 15) ((10 - cost 1) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1758 : checkFrom true (([] ++ [1]) ++ [16]) 11 16 ((35 - width true 1) - width true 16) ((7 - isAnchor 1) - isAnchor 16) ((10 - cost 1) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1759 : checkFrom true (([] ++ [1]) ++ [17]) 11 17 ((35 - width true 1) - width true 17) ((7 - isAnchor 1) - isAnchor 17) ((10 - cost 1) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1760 : checkFrom true (([] ++ [1]) ++ [18]) 11 18 ((35 - width true 1) - width true 18) ((7 - isAnchor 1) - isAnchor 18) ((10 - cost 1) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1761 : checkFrom true (([] ++ [1]) ++ [19]) 11 19 ((35 - width true 1) - width true 19) ((7 - isAnchor 1) - isAnchor 19) ((10 - cost 1) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1762 : checkFrom true (([] ++ [1]) ++ [20]) 11 20 ((35 - width true 1) - width true 20) ((7 - isAnchor 1) - isAnchor 20) ((10 - cost 1) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1763 : checkFrom true (([] ++ [1]) ++ [21]) 11 21 ((35 - width true 1) - width true 21) ((7 - isAnchor 1) - isAnchor 21) ((10 - cost 1) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1764 : checkFrom true (([] ++ [1]) ++ [22]) 11 22 ((35 - width true 1) - width true 22) ((7 - isAnchor 1) - isAnchor 22) ((10 - cost 1) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1257 : checkFrom true ([] ++ [1]) 12 1 (35 - width true 1) (7 - isAnchor 1) (10 - cost 1) = true :=
  checkFrom_split true ([] ++ [1]) 11 1 (35 - width true 1) (7 - isAnchor 1) (10 - cost 1) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1258
      · exact chk1581
      · exact chk1705
      · exact chk1746
      · exact chk1747
      · exact chk1748
      · exact chk1749
      · exact chk1750
      · exact chk1751
      · exact chk1752
      · exact chk1753
      · exact chk1754
      · exact chk1755
      · exact chk1756
      · exact chk1757
      · exact chk1758
      · exact chk1759
      · exact chk1760
      · exact chk1761
      · exact chk1762
      · exact chk1763
      · exact chk1764
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1768 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [2]) 9 2 ((((35 - width true 2) - width true 2) - width true 2) - width true 2) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 2) ((((10 - cost 2) - cost 2) - cost 2) - cost 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1770 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [2]) ++ [3]) ++ [3]) 8 3 (((((35 - width true 2) - width true 2) - width true 2) - width true 3) - width true 3) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 3) (((((10 - cost 2) - cost 2) - cost 2) - cost 3) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1771 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [2]) ++ [3]) ++ [5]) 8 5 (((((35 - width true 2) - width true 2) - width true 2) - width true 3) - width true 5) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 5) (((((10 - cost 2) - cost 2) - cost 2) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1772 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [2]) ++ [3]) ++ [6]) 8 6 (((((35 - width true 2) - width true 2) - width true 2) - width true 3) - width true 6) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 6) (((((10 - cost 2) - cost 2) - cost 2) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1773 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [2]) ++ [3]) ++ [7]) 8 7 (((((35 - width true 2) - width true 2) - width true 2) - width true 3) - width true 7) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 7) (((((10 - cost 2) - cost 2) - cost 2) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1774 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [2]) ++ [3]) ++ [9]) 8 9 (((((35 - width true 2) - width true 2) - width true 2) - width true 3) - width true 9) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 9) (((((10 - cost 2) - cost 2) - cost 2) - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1775 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [2]) ++ [3]) ++ [12]) 8 12 (((((35 - width true 2) - width true 2) - width true 2) - width true 3) - width true 12) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 12) (((((10 - cost 2) - cost 2) - cost 2) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1776 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [2]) ++ [3]) ++ [13]) 8 13 (((((35 - width true 2) - width true 2) - width true 2) - width true 3) - width true 13) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 13) (((((10 - cost 2) - cost 2) - cost 2) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1777 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [2]) ++ [3]) ++ [14]) 8 14 (((((35 - width true 2) - width true 2) - width true 2) - width true 3) - width true 14) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 14) (((((10 - cost 2) - cost 2) - cost 2) - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1778 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [2]) ++ [3]) ++ [15]) 8 15 (((((35 - width true 2) - width true 2) - width true 2) - width true 3) - width true 15) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 15) (((((10 - cost 2) - cost 2) - cost 2) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1779 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [2]) ++ [3]) ++ [16]) 8 16 (((((35 - width true 2) - width true 2) - width true 2) - width true 3) - width true 16) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 16) (((((10 - cost 2) - cost 2) - cost 2) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1780 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [2]) ++ [3]) ++ [18]) 8 18 (((((35 - width true 2) - width true 2) - width true 2) - width true 3) - width true 18) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 18) (((((10 - cost 2) - cost 2) - cost 2) - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1781 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [2]) ++ [3]) ++ [20]) 8 20 (((((35 - width true 2) - width true 2) - width true 2) - width true 3) - width true 20) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 20) (((((10 - cost 2) - cost 2) - cost 2) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1782 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [2]) ++ [3]) ++ [21]) 8 21 (((((35 - width true 2) - width true 2) - width true 2) - width true 3) - width true 21) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 21) (((((10 - cost 2) - cost 2) - cost 2) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1783 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [2]) ++ [3]) ++ [22]) 8 22 (((((35 - width true 2) - width true 2) - width true 2) - width true 3) - width true 22) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 22) (((((10 - cost 2) - cost 2) - cost 2) - cost 3) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1769 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [3]) 9 3 ((((35 - width true 2) - width true 2) - width true 2) - width true 3) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) ((((10 - cost 2) - cost 2) - cost 2) - cost 3) = true :=
  checkFrom_split true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [3]) 8 3 ((((35 - width true 2) - width true 2) - width true 2) - width true 3) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 3) ((((10 - cost 2) - cost 2) - cost 2) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1770
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1771
      · exact chk1772
      · exact chk1773
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1774
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1775
      · exact chk1776
      · exact chk1777
      · exact chk1778
      · exact chk1779
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1780
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1781
      · exact chk1782
      · exact chk1783
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1784 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [4]) 9 4 ((((35 - width true 2) - width true 2) - width true 2) - width true 4) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 4) ((((10 - cost 2) - cost 2) - cost 2) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1785 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [5]) 9 5 ((((35 - width true 2) - width true 2) - width true 2) - width true 5) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 5) ((((10 - cost 2) - cost 2) - cost 2) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1786 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [6]) 9 6 ((((35 - width true 2) - width true 2) - width true 2) - width true 6) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 6) ((((10 - cost 2) - cost 2) - cost 2) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1787 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [7]) 9 7 ((((35 - width true 2) - width true 2) - width true 2) - width true 7) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 7) ((((10 - cost 2) - cost 2) - cost 2) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1788 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [8]) 9 8 ((((35 - width true 2) - width true 2) - width true 2) - width true 8) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 8) ((((10 - cost 2) - cost 2) - cost 2) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1789 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [9]) 9 9 ((((35 - width true 2) - width true 2) - width true 2) - width true 9) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 9) ((((10 - cost 2) - cost 2) - cost 2) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1790 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [10]) 9 10 ((((35 - width true 2) - width true 2) - width true 2) - width true 10) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 10) ((((10 - cost 2) - cost 2) - cost 2) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1791 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [11]) 9 11 ((((35 - width true 2) - width true 2) - width true 2) - width true 11) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 11) ((((10 - cost 2) - cost 2) - cost 2) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1792 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [12]) 9 12 ((((35 - width true 2) - width true 2) - width true 2) - width true 12) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 12) ((((10 - cost 2) - cost 2) - cost 2) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1793 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [13]) 9 13 ((((35 - width true 2) - width true 2) - width true 2) - width true 13) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 13) ((((10 - cost 2) - cost 2) - cost 2) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1794 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [14]) 9 14 ((((35 - width true 2) - width true 2) - width true 2) - width true 14) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 14) ((((10 - cost 2) - cost 2) - cost 2) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1795 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [15]) 9 15 ((((35 - width true 2) - width true 2) - width true 2) - width true 15) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 15) ((((10 - cost 2) - cost 2) - cost 2) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1796 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [16]) 9 16 ((((35 - width true 2) - width true 2) - width true 2) - width true 16) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 16) ((((10 - cost 2) - cost 2) - cost 2) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1797 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [17]) 9 17 ((((35 - width true 2) - width true 2) - width true 2) - width true 17) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 17) ((((10 - cost 2) - cost 2) - cost 2) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1798 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [18]) 9 18 ((((35 - width true 2) - width true 2) - width true 2) - width true 18) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 18) ((((10 - cost 2) - cost 2) - cost 2) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1799 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [20]) 9 20 ((((35 - width true 2) - width true 2) - width true 2) - width true 20) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 20) ((((10 - cost 2) - cost 2) - cost 2) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1800 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [21]) 9 21 ((((35 - width true 2) - width true 2) - width true 2) - width true 21) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 21) ((((10 - cost 2) - cost 2) - cost 2) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1801 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [2]) ++ [22]) 9 22 ((((35 - width true 2) - width true 2) - width true 2) - width true 22) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) - isAnchor 22) ((((10 - cost 2) - cost 2) - cost 2) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1767 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [2]) 10 2 (((35 - width true 2) - width true 2) - width true 2) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) (((10 - cost 2) - cost 2) - cost 2) = true :=
  checkFrom_split true ((([] ++ [2]) ++ [2]) ++ [2]) 9 2 (((35 - width true 2) - width true 2) - width true 2) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 2) (((10 - cost 2) - cost 2) - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1768
      · exact chk1769
      · exact chk1784
      · exact chk1785
      · exact chk1786
      · exact chk1787
      · exact chk1788
      · exact chk1789
      · exact chk1790
      · exact chk1791
      · exact chk1792
      · exact chk1793
      · exact chk1794
      · exact chk1795
      · exact chk1796
      · exact chk1797
      · exact chk1798
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1799
      · exact chk1800
      · exact chk1801
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1804 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [3]) ++ [3]) ++ [3]) 8 3 (((((35 - width true 2) - width true 2) - width true 3) - width true 3) - width true 3) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 3) (((((10 - cost 2) - cost 2) - cost 3) - cost 3) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1805 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [3]) ++ [3]) ++ [5]) 8 5 (((((35 - width true 2) - width true 2) - width true 3) - width true 3) - width true 5) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 5) (((((10 - cost 2) - cost 2) - cost 3) - cost 3) - cost 5) = true :=
  checkFrom_split true ((((([] ++ [2]) ++ [2]) ++ [3]) ++ [3]) ++ [5]) 7 5 (((((35 - width true 2) - width true 2) - width true 3) - width true 3) - width true 5) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 5) (((((10 - cost 2) - cost 2) - cost 3) - cost 3) - cost 5) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1806 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [3]) ++ [3]) ++ [6]) 8 6 (((((35 - width true 2) - width true 2) - width true 3) - width true 3) - width true 6) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 6) (((((10 - cost 2) - cost 2) - cost 3) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1807 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [3]) ++ [3]) ++ [7]) 8 7 (((((35 - width true 2) - width true 2) - width true 3) - width true 3) - width true 7) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 7) (((((10 - cost 2) - cost 2) - cost 3) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1808 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [3]) ++ [3]) ++ [9]) 8 9 (((((35 - width true 2) - width true 2) - width true 3) - width true 3) - width true 9) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 9) (((((10 - cost 2) - cost 2) - cost 3) - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1809 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [3]) ++ [3]) ++ [11]) 8 11 (((((35 - width true 2) - width true 2) - width true 3) - width true 3) - width true 11) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 11) (((((10 - cost 2) - cost 2) - cost 3) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1810 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [3]) ++ [3]) ++ [12]) 8 12 (((((35 - width true 2) - width true 2) - width true 3) - width true 3) - width true 12) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 12) (((((10 - cost 2) - cost 2) - cost 3) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1811 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [3]) ++ [3]) ++ [13]) 8 13 (((((35 - width true 2) - width true 2) - width true 3) - width true 3) - width true 13) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 13) (((((10 - cost 2) - cost 2) - cost 3) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1812 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [3]) ++ [3]) ++ [14]) 8 14 (((((35 - width true 2) - width true 2) - width true 3) - width true 3) - width true 14) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 14) (((((10 - cost 2) - cost 2) - cost 3) - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1813 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [3]) ++ [3]) ++ [15]) 8 15 (((((35 - width true 2) - width true 2) - width true 3) - width true 3) - width true 15) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 15) (((((10 - cost 2) - cost 2) - cost 3) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1814 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [3]) ++ [3]) ++ [16]) 8 16 (((((35 - width true 2) - width true 2) - width true 3) - width true 3) - width true 16) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 16) (((((10 - cost 2) - cost 2) - cost 3) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1815 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [3]) ++ [3]) ++ [18]) 8 18 (((((35 - width true 2) - width true 2) - width true 3) - width true 3) - width true 18) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 18) (((((10 - cost 2) - cost 2) - cost 3) - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1816 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [3]) ++ [3]) ++ [20]) 8 20 (((((35 - width true 2) - width true 2) - width true 3) - width true 3) - width true 20) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 20) (((((10 - cost 2) - cost 2) - cost 3) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1817 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [3]) ++ [3]) ++ [21]) 8 21 (((((35 - width true 2) - width true 2) - width true 3) - width true 3) - width true 21) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 21) (((((10 - cost 2) - cost 2) - cost 3) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1818 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [3]) ++ [3]) ++ [22]) 8 22 (((((35 - width true 2) - width true 2) - width true 3) - width true 3) - width true 22) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 3) - isAnchor 22) (((((10 - cost 2) - cost 2) - cost 3) - cost 3) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1803 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [3]) 9 3 ((((35 - width true 2) - width true 2) - width true 3) - width true 3) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 3) ((((10 - cost 2) - cost 2) - cost 3) - cost 3) = true :=
  checkFrom_split true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [3]) 8 3 ((((35 - width true 2) - width true 2) - width true 3) - width true 3) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 3) ((((10 - cost 2) - cost 2) - cost 3) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1804
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1805
      · exact chk1806
      · exact chk1807
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1808
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1809
      · exact chk1810
      · exact chk1811
      · exact chk1812
      · exact chk1813
      · exact chk1814
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1815
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1816
      · exact chk1817
      · exact chk1818
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1819 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [4]) 9 4 ((((35 - width true 2) - width true 2) - width true 3) - width true 4) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 4) ((((10 - cost 2) - cost 2) - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1820 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [5]) 9 5 ((((35 - width true 2) - width true 2) - width true 3) - width true 5) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 5) ((((10 - cost 2) - cost 2) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1821 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [6]) 9 6 ((((35 - width true 2) - width true 2) - width true 3) - width true 6) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 6) ((((10 - cost 2) - cost 2) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1822 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [7]) 9 7 ((((35 - width true 2) - width true 2) - width true 3) - width true 7) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 7) ((((10 - cost 2) - cost 2) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1823 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [8]) 9 8 ((((35 - width true 2) - width true 2) - width true 3) - width true 8) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 8) ((((10 - cost 2) - cost 2) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1824 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [9]) 9 9 ((((35 - width true 2) - width true 2) - width true 3) - width true 9) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 9) ((((10 - cost 2) - cost 2) - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1825 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [10]) 9 10 ((((35 - width true 2) - width true 2) - width true 3) - width true 10) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 10) ((((10 - cost 2) - cost 2) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1826 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [11]) 9 11 ((((35 - width true 2) - width true 2) - width true 3) - width true 11) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 11) ((((10 - cost 2) - cost 2) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1827 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [12]) 9 12 ((((35 - width true 2) - width true 2) - width true 3) - width true 12) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 12) ((((10 - cost 2) - cost 2) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1828 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [13]) 9 13 ((((35 - width true 2) - width true 2) - width true 3) - width true 13) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 13) ((((10 - cost 2) - cost 2) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1829 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [14]) 9 14 ((((35 - width true 2) - width true 2) - width true 3) - width true 14) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 14) ((((10 - cost 2) - cost 2) - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1830 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [15]) 9 15 ((((35 - width true 2) - width true 2) - width true 3) - width true 15) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 15) ((((10 - cost 2) - cost 2) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1831 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [16]) 9 16 ((((35 - width true 2) - width true 2) - width true 3) - width true 16) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 16) ((((10 - cost 2) - cost 2) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1832 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [17]) 9 17 ((((35 - width true 2) - width true 2) - width true 3) - width true 17) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 17) ((((10 - cost 2) - cost 2) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1833 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [18]) 9 18 ((((35 - width true 2) - width true 2) - width true 3) - width true 18) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 18) ((((10 - cost 2) - cost 2) - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1834 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [20]) 9 20 ((((35 - width true 2) - width true 2) - width true 3) - width true 20) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 20) ((((10 - cost 2) - cost 2) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1835 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [21]) 9 21 ((((35 - width true 2) - width true 2) - width true 3) - width true 21) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 21) ((((10 - cost 2) - cost 2) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1836 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [3]) ++ [22]) 9 22 ((((35 - width true 2) - width true 2) - width true 3) - width true 22) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) - isAnchor 22) ((((10 - cost 2) - cost 2) - cost 3) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1802 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [3]) 10 3 (((35 - width true 2) - width true 2) - width true 3) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) (((10 - cost 2) - cost 2) - cost 3) = true :=
  checkFrom_split true ((([] ++ [2]) ++ [2]) ++ [3]) 9 3 (((35 - width true 2) - width true 2) - width true 3) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 3) (((10 - cost 2) - cost 2) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1803
      · exact chk1819
      · exact chk1820
      · exact chk1821
      · exact chk1822
      · exact chk1823
      · exact chk1824
      · exact chk1825
      · exact chk1826
      · exact chk1827
      · exact chk1828
      · exact chk1829
      · exact chk1830
      · exact chk1831
      · exact chk1832
      · exact chk1833
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1834
      · exact chk1835
      · exact chk1836
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1837 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [4]) 10 4 (((35 - width true 2) - width true 2) - width true 4) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 4) (((10 - cost 2) - cost 2) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1838 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [5]) 10 5 (((35 - width true 2) - width true 2) - width true 5) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 5) (((10 - cost 2) - cost 2) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1839 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [6]) 10 6 (((35 - width true 2) - width true 2) - width true 6) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 6) (((10 - cost 2) - cost 2) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1842 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [7]) ++ [7]) ++ [7]) 8 7 (((((35 - width true 2) - width true 2) - width true 7) - width true 7) - width true 7) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 7) - isAnchor 7) (((((10 - cost 2) - cost 2) - cost 7) - cost 7) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1843 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [7]) ++ [7]) ++ [8]) 8 8 (((((35 - width true 2) - width true 2) - width true 7) - width true 7) - width true 8) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 7) - isAnchor 8) (((((10 - cost 2) - cost 2) - cost 7) - cost 7) - cost 8) = true :=
  checkFrom_split true ((((([] ++ [2]) ++ [2]) ++ [7]) ++ [7]) ++ [8]) 7 8 (((((35 - width true 2) - width true 2) - width true 7) - width true 7) - width true 8) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 7) - isAnchor 8) (((((10 - cost 2) - cost 2) - cost 7) - cost 7) - cost 8) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1844 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [7]) ++ [7]) ++ [9]) 8 9 (((((35 - width true 2) - width true 2) - width true 7) - width true 7) - width true 9) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 7) - isAnchor 9) (((((10 - cost 2) - cost 2) - cost 7) - cost 7) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1845 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [7]) ++ [7]) ++ [10]) 8 10 (((((35 - width true 2) - width true 2) - width true 7) - width true 7) - width true 10) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 7) - isAnchor 10) (((((10 - cost 2) - cost 2) - cost 7) - cost 7) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1846 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [7]) ++ [7]) ++ [11]) 8 11 (((((35 - width true 2) - width true 2) - width true 7) - width true 7) - width true 11) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 7) - isAnchor 11) (((((10 - cost 2) - cost 2) - cost 7) - cost 7) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1847 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [7]) ++ [7]) ++ [12]) 8 12 (((((35 - width true 2) - width true 2) - width true 7) - width true 7) - width true 12) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 7) - isAnchor 12) (((((10 - cost 2) - cost 2) - cost 7) - cost 7) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1848 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [7]) ++ [7]) ++ [13]) 8 13 (((((35 - width true 2) - width true 2) - width true 7) - width true 7) - width true 13) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 7) - isAnchor 13) (((((10 - cost 2) - cost 2) - cost 7) - cost 7) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1849 : checkFrom true ((((([] ++ [2]) ++ [2]) ++ [7]) ++ [7]) ++ [14]) 8 14 (((((35 - width true 2) - width true 2) - width true 7) - width true 7) - width true 14) (((((7 - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 7) - isAnchor 14) (((((10 - cost 2) - cost 2) - cost 7) - cost 7) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1841 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [7]) ++ [7]) 9 7 ((((35 - width true 2) - width true 2) - width true 7) - width true 7) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 7) ((((10 - cost 2) - cost 2) - cost 7) - cost 7) = true :=
  checkFrom_split true (((([] ++ [2]) ++ [2]) ++ [7]) ++ [7]) 8 7 ((((35 - width true 2) - width true 2) - width true 7) - width true 7) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 7) ((((10 - cost 2) - cost 2) - cost 7) - cost 7) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1842
      · exact chk1843
      · exact chk1844
      · exact chk1845
      · exact chk1846
      · exact chk1847
      · exact chk1848
      · exact chk1849
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1850 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [7]) ++ [8]) 9 8 ((((35 - width true 2) - width true 2) - width true 7) - width true 8) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 8) ((((10 - cost 2) - cost 2) - cost 7) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1851 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [7]) ++ [9]) 9 9 ((((35 - width true 2) - width true 2) - width true 7) - width true 9) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 9) ((((10 - cost 2) - cost 2) - cost 7) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1852 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [7]) ++ [10]) 9 10 ((((35 - width true 2) - width true 2) - width true 7) - width true 10) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 10) ((((10 - cost 2) - cost 2) - cost 7) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1853 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [7]) ++ [11]) 9 11 ((((35 - width true 2) - width true 2) - width true 7) - width true 11) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 11) ((((10 - cost 2) - cost 2) - cost 7) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1854 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [7]) ++ [12]) 9 12 ((((35 - width true 2) - width true 2) - width true 7) - width true 12) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 12) ((((10 - cost 2) - cost 2) - cost 7) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1855 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [7]) ++ [13]) 9 13 ((((35 - width true 2) - width true 2) - width true 7) - width true 13) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 13) ((((10 - cost 2) - cost 2) - cost 7) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1856 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [7]) ++ [14]) 9 14 ((((35 - width true 2) - width true 2) - width true 7) - width true 14) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 14) ((((10 - cost 2) - cost 2) - cost 7) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1857 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [7]) ++ [15]) 9 15 ((((35 - width true 2) - width true 2) - width true 7) - width true 15) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 15) ((((10 - cost 2) - cost 2) - cost 7) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1858 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [7]) ++ [16]) 9 16 ((((35 - width true 2) - width true 2) - width true 7) - width true 16) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 7) - isAnchor 16) ((((10 - cost 2) - cost 2) - cost 7) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1840 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [7]) 10 7 (((35 - width true 2) - width true 2) - width true 7) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 7) (((10 - cost 2) - cost 2) - cost 7) = true :=
  checkFrom_split true ((([] ++ [2]) ++ [2]) ++ [7]) 9 7 (((35 - width true 2) - width true 2) - width true 7) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 7) (((10 - cost 2) - cost 2) - cost 7) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1841
      · exact chk1850
      · exact chk1851
      · exact chk1852
      · exact chk1853
      · exact chk1854
      · exact chk1855
      · exact chk1856
      · exact chk1857
      · exact chk1858
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1860 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [8]) ++ [9]) 9 9 ((((35 - width true 2) - width true 2) - width true 8) - width true 9) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 8) - isAnchor 9) ((((10 - cost 2) - cost 2) - cost 8) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1861 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [8]) ++ [12]) 9 12 ((((35 - width true 2) - width true 2) - width true 8) - width true 12) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 8) - isAnchor 12) ((((10 - cost 2) - cost 2) - cost 8) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1862 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [8]) ++ [13]) 9 13 ((((35 - width true 2) - width true 2) - width true 8) - width true 13) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 8) - isAnchor 13) ((((10 - cost 2) - cost 2) - cost 8) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1863 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [8]) ++ [14]) 9 14 ((((35 - width true 2) - width true 2) - width true 8) - width true 14) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 8) - isAnchor 14) ((((10 - cost 2) - cost 2) - cost 8) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1864 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [8]) ++ [15]) 9 15 ((((35 - width true 2) - width true 2) - width true 8) - width true 15) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 8) - isAnchor 15) ((((10 - cost 2) - cost 2) - cost 8) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1865 : checkFrom true (((([] ++ [2]) ++ [2]) ++ [8]) ++ [16]) 9 16 ((((35 - width true 2) - width true 2) - width true 8) - width true 16) ((((7 - isAnchor 2) - isAnchor 2) - isAnchor 8) - isAnchor 16) ((((10 - cost 2) - cost 2) - cost 8) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1859 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [8]) 10 8 (((35 - width true 2) - width true 2) - width true 8) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 8) (((10 - cost 2) - cost 2) - cost 8) = true :=
  checkFrom_split true ((([] ++ [2]) ++ [2]) ++ [8]) 9 8 (((35 - width true 2) - width true 2) - width true 8) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 8) (((10 - cost 2) - cost 2) - cost 8) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1860
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact chk1861
      · exact chk1862
      · exact chk1863
      · exact chk1864
      · exact chk1865
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
      · exact absurd (And.intro h3 (And.intro h4 h5)) (by decide)
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1866 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [9]) 10 9 (((35 - width true 2) - width true 2) - width true 9) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 9) (((10 - cost 2) - cost 2) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1867 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [10]) 10 10 (((35 - width true 2) - width true 2) - width true 10) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 10) (((10 - cost 2) - cost 2) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1868 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [11]) 10 11 (((35 - width true 2) - width true 2) - width true 11) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 11) (((10 - cost 2) - cost 2) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1869 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [12]) 10 12 (((35 - width true 2) - width true 2) - width true 12) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 12) (((10 - cost 2) - cost 2) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1870 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [13]) 10 13 (((35 - width true 2) - width true 2) - width true 13) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 13) (((10 - cost 2) - cost 2) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1871 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [14]) 10 14 (((35 - width true 2) - width true 2) - width true 14) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 14) (((10 - cost 2) - cost 2) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1872 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [15]) 10 15 (((35 - width true 2) - width true 2) - width true 15) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 15) (((10 - cost 2) - cost 2) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1873 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [16]) 10 16 (((35 - width true 2) - width true 2) - width true 16) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 16) (((10 - cost 2) - cost 2) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1874 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [17]) 10 17 (((35 - width true 2) - width true 2) - width true 17) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 17) (((10 - cost 2) - cost 2) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1875 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [18]) 10 18 (((35 - width true 2) - width true 2) - width true 18) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 18) (((10 - cost 2) - cost 2) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1876 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [19]) 10 19 (((35 - width true 2) - width true 2) - width true 19) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 19) (((10 - cost 2) - cost 2) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1877 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [20]) 10 20 (((35 - width true 2) - width true 2) - width true 20) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 20) (((10 - cost 2) - cost 2) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1878 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [21]) 10 21 (((35 - width true 2) - width true 2) - width true 21) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 21) (((10 - cost 2) - cost 2) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1879 : checkFrom true ((([] ++ [2]) ++ [2]) ++ [22]) 10 22 (((35 - width true 2) - width true 2) - width true 22) (((7 - isAnchor 2) - isAnchor 2) - isAnchor 22) (((10 - cost 2) - cost 2) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1766 : checkFrom true (([] ++ [2]) ++ [2]) 11 2 ((35 - width true 2) - width true 2) ((7 - isAnchor 2) - isAnchor 2) ((10 - cost 2) - cost 2) = true :=
  checkFrom_split true (([] ++ [2]) ++ [2]) 10 2 ((35 - width true 2) - width true 2) ((7 - isAnchor 2) - isAnchor 2) ((10 - cost 2) - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1767
      · exact chk1802
      · exact chk1837
      · exact chk1838
      · exact chk1839
      · exact chk1840
      · exact chk1859
      · exact chk1866
      · exact chk1867
      · exact chk1868
      · exact chk1869
      · exact chk1870
      · exact chk1871
      · exact chk1872
      · exact chk1873
      · exact chk1874
      · exact chk1875
      · exact chk1876
      · exact chk1877
      · exact chk1878
      · exact chk1879
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1881 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [3]) 10 3 (((35 - width true 2) - width true 3) - width true 3) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 3) (((10 - cost 2) - cost 3) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1882 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [4]) 10 4 (((35 - width true 2) - width true 3) - width true 4) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 4) (((10 - cost 2) - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1883 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [5]) 10 5 (((35 - width true 2) - width true 3) - width true 5) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 5) (((10 - cost 2) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1884 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [6]) 10 6 (((35 - width true 2) - width true 3) - width true 6) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 6) (((10 - cost 2) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1885 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [7]) 10 7 (((35 - width true 2) - width true 3) - width true 7) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 7) (((10 - cost 2) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1886 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [8]) 10 8 (((35 - width true 2) - width true 3) - width true 8) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 8) (((10 - cost 2) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1887 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [9]) 10 9 (((35 - width true 2) - width true 3) - width true 9) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 9) (((10 - cost 2) - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1888 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [10]) 10 10 (((35 - width true 2) - width true 3) - width true 10) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 10) (((10 - cost 2) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1889 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [11]) 10 11 (((35 - width true 2) - width true 3) - width true 11) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 11) (((10 - cost 2) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1890 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [12]) 10 12 (((35 - width true 2) - width true 3) - width true 12) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 12) (((10 - cost 2) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1891 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [13]) 10 13 (((35 - width true 2) - width true 3) - width true 13) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 13) (((10 - cost 2) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1892 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [14]) 10 14 (((35 - width true 2) - width true 3) - width true 14) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 14) (((10 - cost 2) - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1893 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [15]) 10 15 (((35 - width true 2) - width true 3) - width true 15) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 15) (((10 - cost 2) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1894 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [16]) 10 16 (((35 - width true 2) - width true 3) - width true 16) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 16) (((10 - cost 2) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1895 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [17]) 10 17 (((35 - width true 2) - width true 3) - width true 17) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 17) (((10 - cost 2) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1896 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [18]) 10 18 (((35 - width true 2) - width true 3) - width true 18) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 18) (((10 - cost 2) - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1897 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [19]) 10 19 (((35 - width true 2) - width true 3) - width true 19) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 19) (((10 - cost 2) - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1898 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [20]) 10 20 (((35 - width true 2) - width true 3) - width true 20) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 20) (((10 - cost 2) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1899 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [21]) 10 21 (((35 - width true 2) - width true 3) - width true 21) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 21) (((10 - cost 2) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1900 : checkFrom true ((([] ++ [2]) ++ [3]) ++ [22]) 10 22 (((35 - width true 2) - width true 3) - width true 22) (((7 - isAnchor 2) - isAnchor 3) - isAnchor 22) (((10 - cost 2) - cost 3) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1880 : checkFrom true (([] ++ [2]) ++ [3]) 11 3 ((35 - width true 2) - width true 3) ((7 - isAnchor 2) - isAnchor 3) ((10 - cost 2) - cost 3) = true :=
  checkFrom_split true (([] ++ [2]) ++ [3]) 10 3 ((35 - width true 2) - width true 3) ((7 - isAnchor 2) - isAnchor 3) ((10 - cost 2) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1881
      · exact chk1882
      · exact chk1883
      · exact chk1884
      · exact chk1885
      · exact chk1886
      · exact chk1887
      · exact chk1888
      · exact chk1889
      · exact chk1890
      · exact chk1891
      · exact chk1892
      · exact chk1893
      · exact chk1894
      · exact chk1895
      · exact chk1896
      · exact chk1897
      · exact chk1898
      · exact chk1899
      · exact chk1900
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1901 : checkFrom true (([] ++ [2]) ++ [4]) 11 4 ((35 - width true 2) - width true 4) ((7 - isAnchor 2) - isAnchor 4) ((10 - cost 2) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1902 : checkFrom true (([] ++ [2]) ++ [5]) 11 5 ((35 - width true 2) - width true 5) ((7 - isAnchor 2) - isAnchor 5) ((10 - cost 2) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1903 : checkFrom true (([] ++ [2]) ++ [6]) 11 6 ((35 - width true 2) - width true 6) ((7 - isAnchor 2) - isAnchor 6) ((10 - cost 2) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1904 : checkFrom true (([] ++ [2]) ++ [7]) 11 7 ((35 - width true 2) - width true 7) ((7 - isAnchor 2) - isAnchor 7) ((10 - cost 2) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1905 : checkFrom true (([] ++ [2]) ++ [8]) 11 8 ((35 - width true 2) - width true 8) ((7 - isAnchor 2) - isAnchor 8) ((10 - cost 2) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1906 : checkFrom true (([] ++ [2]) ++ [9]) 11 9 ((35 - width true 2) - width true 9) ((7 - isAnchor 2) - isAnchor 9) ((10 - cost 2) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1907 : checkFrom true (([] ++ [2]) ++ [10]) 11 10 ((35 - width true 2) - width true 10) ((7 - isAnchor 2) - isAnchor 10) ((10 - cost 2) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1908 : checkFrom true (([] ++ [2]) ++ [11]) 11 11 ((35 - width true 2) - width true 11) ((7 - isAnchor 2) - isAnchor 11) ((10 - cost 2) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1909 : checkFrom true (([] ++ [2]) ++ [12]) 11 12 ((35 - width true 2) - width true 12) ((7 - isAnchor 2) - isAnchor 12) ((10 - cost 2) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1910 : checkFrom true (([] ++ [2]) ++ [13]) 11 13 ((35 - width true 2) - width true 13) ((7 - isAnchor 2) - isAnchor 13) ((10 - cost 2) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1911 : checkFrom true (([] ++ [2]) ++ [14]) 11 14 ((35 - width true 2) - width true 14) ((7 - isAnchor 2) - isAnchor 14) ((10 - cost 2) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1912 : checkFrom true (([] ++ [2]) ++ [15]) 11 15 ((35 - width true 2) - width true 15) ((7 - isAnchor 2) - isAnchor 15) ((10 - cost 2) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1913 : checkFrom true (([] ++ [2]) ++ [16]) 11 16 ((35 - width true 2) - width true 16) ((7 - isAnchor 2) - isAnchor 16) ((10 - cost 2) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1914 : checkFrom true (([] ++ [2]) ++ [17]) 11 17 ((35 - width true 2) - width true 17) ((7 - isAnchor 2) - isAnchor 17) ((10 - cost 2) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1915 : checkFrom true (([] ++ [2]) ++ [18]) 11 18 ((35 - width true 2) - width true 18) ((7 - isAnchor 2) - isAnchor 18) ((10 - cost 2) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1916 : checkFrom true (([] ++ [2]) ++ [19]) 11 19 ((35 - width true 2) - width true 19) ((7 - isAnchor 2) - isAnchor 19) ((10 - cost 2) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1917 : checkFrom true (([] ++ [2]) ++ [20]) 11 20 ((35 - width true 2) - width true 20) ((7 - isAnchor 2) - isAnchor 20) ((10 - cost 2) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1918 : checkFrom true (([] ++ [2]) ++ [21]) 11 21 ((35 - width true 2) - width true 21) ((7 - isAnchor 2) - isAnchor 21) ((10 - cost 2) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1919 : checkFrom true (([] ++ [2]) ++ [22]) 11 22 ((35 - width true 2) - width true 22) ((7 - isAnchor 2) - isAnchor 22) ((10 - cost 2) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1765 : checkFrom true ([] ++ [2]) 12 2 (35 - width true 2) (7 - isAnchor 2) (10 - cost 2) = true :=
  checkFrom_split true ([] ++ [2]) 11 2 (35 - width true 2) (7 - isAnchor 2) (10 - cost 2) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1766
      · exact chk1880
      · exact chk1901
      · exact chk1902
      · exact chk1903
      · exact chk1904
      · exact chk1905
      · exact chk1906
      · exact chk1907
      · exact chk1908
      · exact chk1909
      · exact chk1910
      · exact chk1911
      · exact chk1912
      · exact chk1913
      · exact chk1914
      · exact chk1915
      · exact chk1916
      · exact chk1917
      · exact chk1918
      · exact chk1919
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1922 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [3]) 10 3 (((35 - width true 3) - width true 3) - width true 3) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 3) (((10 - cost 3) - cost 3) - cost 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1923 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [4]) 10 4 (((35 - width true 3) - width true 3) - width true 4) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 4) (((10 - cost 3) - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1924 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [5]) 10 5 (((35 - width true 3) - width true 3) - width true 5) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 5) (((10 - cost 3) - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1925 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [6]) 10 6 (((35 - width true 3) - width true 3) - width true 6) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 6) (((10 - cost 3) - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1926 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [7]) 10 7 (((35 - width true 3) - width true 3) - width true 7) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 7) (((10 - cost 3) - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1927 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [8]) 10 8 (((35 - width true 3) - width true 3) - width true 8) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 8) (((10 - cost 3) - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1928 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [9]) 10 9 (((35 - width true 3) - width true 3) - width true 9) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 9) (((10 - cost 3) - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1929 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [10]) 10 10 (((35 - width true 3) - width true 3) - width true 10) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 10) (((10 - cost 3) - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1930 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [11]) 10 11 (((35 - width true 3) - width true 3) - width true 11) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 11) (((10 - cost 3) - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1931 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [12]) 10 12 (((35 - width true 3) - width true 3) - width true 12) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 12) (((10 - cost 3) - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1932 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [13]) 10 13 (((35 - width true 3) - width true 3) - width true 13) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 13) (((10 - cost 3) - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1933 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [14]) 10 14 (((35 - width true 3) - width true 3) - width true 14) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 14) (((10 - cost 3) - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1934 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [15]) 10 15 (((35 - width true 3) - width true 3) - width true 15) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 15) (((10 - cost 3) - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1935 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [16]) 10 16 (((35 - width true 3) - width true 3) - width true 16) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 16) (((10 - cost 3) - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1936 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [17]) 10 17 (((35 - width true 3) - width true 3) - width true 17) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 17) (((10 - cost 3) - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1937 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [18]) 10 18 (((35 - width true 3) - width true 3) - width true 18) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 18) (((10 - cost 3) - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1938 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [19]) 10 19 (((35 - width true 3) - width true 3) - width true 19) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 19) (((10 - cost 3) - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1939 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [20]) 10 20 (((35 - width true 3) - width true 3) - width true 20) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 20) (((10 - cost 3) - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1940 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [21]) 10 21 (((35 - width true 3) - width true 3) - width true 21) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 21) (((10 - cost 3) - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1941 : checkFrom true ((([] ++ [3]) ++ [3]) ++ [22]) 10 22 (((35 - width true 3) - width true 3) - width true 22) (((7 - isAnchor 3) - isAnchor 3) - isAnchor 22) (((10 - cost 3) - cost 3) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1921 : checkFrom true (([] ++ [3]) ++ [3]) 11 3 ((35 - width true 3) - width true 3) ((7 - isAnchor 3) - isAnchor 3) ((10 - cost 3) - cost 3) = true :=
  checkFrom_split true (([] ++ [3]) ++ [3]) 10 3 ((35 - width true 3) - width true 3) ((7 - isAnchor 3) - isAnchor 3) ((10 - cost 3) - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1922
      · exact chk1923
      · exact chk1924
      · exact chk1925
      · exact chk1926
      · exact chk1927
      · exact chk1928
      · exact chk1929
      · exact chk1930
      · exact chk1931
      · exact chk1932
      · exact chk1933
      · exact chk1934
      · exact chk1935
      · exact chk1936
      · exact chk1937
      · exact chk1938
      · exact chk1939
      · exact chk1940
      · exact chk1941
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1942 : checkFrom true (([] ++ [3]) ++ [4]) 11 4 ((35 - width true 3) - width true 4) ((7 - isAnchor 3) - isAnchor 4) ((10 - cost 3) - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1943 : checkFrom true (([] ++ [3]) ++ [5]) 11 5 ((35 - width true 3) - width true 5) ((7 - isAnchor 3) - isAnchor 5) ((10 - cost 3) - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1944 : checkFrom true (([] ++ [3]) ++ [6]) 11 6 ((35 - width true 3) - width true 6) ((7 - isAnchor 3) - isAnchor 6) ((10 - cost 3) - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1945 : checkFrom true (([] ++ [3]) ++ [7]) 11 7 ((35 - width true 3) - width true 7) ((7 - isAnchor 3) - isAnchor 7) ((10 - cost 3) - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1946 : checkFrom true (([] ++ [3]) ++ [8]) 11 8 ((35 - width true 3) - width true 8) ((7 - isAnchor 3) - isAnchor 8) ((10 - cost 3) - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1947 : checkFrom true (([] ++ [3]) ++ [9]) 11 9 ((35 - width true 3) - width true 9) ((7 - isAnchor 3) - isAnchor 9) ((10 - cost 3) - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1948 : checkFrom true (([] ++ [3]) ++ [10]) 11 10 ((35 - width true 3) - width true 10) ((7 - isAnchor 3) - isAnchor 10) ((10 - cost 3) - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1949 : checkFrom true (([] ++ [3]) ++ [11]) 11 11 ((35 - width true 3) - width true 11) ((7 - isAnchor 3) - isAnchor 11) ((10 - cost 3) - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1950 : checkFrom true (([] ++ [3]) ++ [12]) 11 12 ((35 - width true 3) - width true 12) ((7 - isAnchor 3) - isAnchor 12) ((10 - cost 3) - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1951 : checkFrom true (([] ++ [3]) ++ [13]) 11 13 ((35 - width true 3) - width true 13) ((7 - isAnchor 3) - isAnchor 13) ((10 - cost 3) - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1952 : checkFrom true (([] ++ [3]) ++ [14]) 11 14 ((35 - width true 3) - width true 14) ((7 - isAnchor 3) - isAnchor 14) ((10 - cost 3) - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1953 : checkFrom true (([] ++ [3]) ++ [15]) 11 15 ((35 - width true 3) - width true 15) ((7 - isAnchor 3) - isAnchor 15) ((10 - cost 3) - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1954 : checkFrom true (([] ++ [3]) ++ [16]) 11 16 ((35 - width true 3) - width true 16) ((7 - isAnchor 3) - isAnchor 16) ((10 - cost 3) - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1955 : checkFrom true (([] ++ [3]) ++ [17]) 11 17 ((35 - width true 3) - width true 17) ((7 - isAnchor 3) - isAnchor 17) ((10 - cost 3) - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1956 : checkFrom true (([] ++ [3]) ++ [18]) 11 18 ((35 - width true 3) - width true 18) ((7 - isAnchor 3) - isAnchor 18) ((10 - cost 3) - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1957 : checkFrom true (([] ++ [3]) ++ [19]) 11 19 ((35 - width true 3) - width true 19) ((7 - isAnchor 3) - isAnchor 19) ((10 - cost 3) - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1958 : checkFrom true (([] ++ [3]) ++ [20]) 11 20 ((35 - width true 3) - width true 20) ((7 - isAnchor 3) - isAnchor 20) ((10 - cost 3) - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1959 : checkFrom true (([] ++ [3]) ++ [21]) 11 21 ((35 - width true 3) - width true 21) ((7 - isAnchor 3) - isAnchor 21) ((10 - cost 3) - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1960 : checkFrom true (([] ++ [3]) ++ [22]) 11 22 ((35 - width true 3) - width true 22) ((7 - isAnchor 3) - isAnchor 22) ((10 - cost 3) - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1920 : checkFrom true ([] ++ [3]) 12 3 (35 - width true 3) (7 - isAnchor 3) (10 - cost 3) = true :=
  checkFrom_split true ([] ++ [3]) 11 3 (35 - width true 3) (7 - isAnchor 3) (10 - cost 3) (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1921
      · exact chk1942
      · exact chk1943
      · exact chk1944
      · exact chk1945
      · exact chk1946
      · exact chk1947
      · exact chk1948
      · exact chk1949
      · exact chk1950
      · exact chk1951
      · exact chk1952
      · exact chk1953
      · exact chk1954
      · exact chk1955
      · exact chk1956
      · exact chk1957
      · exact chk1958
      · exact chk1959
      · exact chk1960
    )

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1961 : checkFrom true ([] ++ [4]) 12 4 (35 - width true 4) (7 - isAnchor 4) (10 - cost 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1962 : checkFrom true ([] ++ [5]) 12 5 (35 - width true 5) (7 - isAnchor 5) (10 - cost 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1963 : checkFrom true ([] ++ [6]) 12 6 (35 - width true 6) (7 - isAnchor 6) (10 - cost 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1964 : checkFrom true ([] ++ [7]) 12 7 (35 - width true 7) (7 - isAnchor 7) (10 - cost 7) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1965 : checkFrom true ([] ++ [8]) 12 8 (35 - width true 8) (7 - isAnchor 8) (10 - cost 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1966 : checkFrom true ([] ++ [9]) 12 9 (35 - width true 9) (7 - isAnchor 9) (10 - cost 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1967 : checkFrom true ([] ++ [10]) 12 10 (35 - width true 10) (7 - isAnchor 10) (10 - cost 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1968 : checkFrom true ([] ++ [11]) 12 11 (35 - width true 11) (7 - isAnchor 11) (10 - cost 11) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1969 : checkFrom true ([] ++ [12]) 12 12 (35 - width true 12) (7 - isAnchor 12) (10 - cost 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1970 : checkFrom true ([] ++ [13]) 12 13 (35 - width true 13) (7 - isAnchor 13) (10 - cost 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1971 : checkFrom true ([] ++ [14]) 12 14 (35 - width true 14) (7 - isAnchor 14) (10 - cost 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1972 : checkFrom true ([] ++ [15]) 12 15 (35 - width true 15) (7 - isAnchor 15) (10 - cost 15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1973 : checkFrom true ([] ++ [16]) 12 16 (35 - width true 16) (7 - isAnchor 16) (10 - cost 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1974 : checkFrom true ([] ++ [17]) 12 17 (35 - width true 17) (7 - isAnchor 17) (10 - cost 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1975 : checkFrom true ([] ++ [18]) 12 18 (35 - width true 18) (7 - isAnchor 18) (10 - cost 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1976 : checkFrom true ([] ++ [19]) 12 19 (35 - width true 19) (7 - isAnchor 19) (10 - cost 19) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1977 : checkFrom true ([] ++ [20]) 12 20 (35 - width true 20) (7 - isAnchor 20) (10 - cost 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1978 : checkFrom true ([] ++ [21]) 12 21 (35 - width true 21) (7 - isAnchor 21) (10 - cost 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1979 : checkFrom true ([] ++ [22]) 12 22 (35 - width true 22) (7 - isAnchor 22) (10 - cost 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk1056 : checkFrom true [] 13 0 35 7 10 = true :=
  checkFrom_split true [] 12 0 35 7 10 (by decide +kernel)
    (fun k h1 h2 h3 h4 h5 => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact chk1057
      · exact chk1257
      · exact chk1765
      · exact chk1920
      · exact chk1961
      · exact chk1962
      · exact chk1963
      · exact chk1964
      · exact chk1965
      · exact chk1966
      · exact chk1967
      · exact chk1968
      · exact chk1969
      · exact chk1970
      · exact chk1971
      · exact chk1972
      · exact chk1973
      · exact chk1974
      · exact chk1975
      · exact chk1976
      · exact chk1977
      · exact chk1978
      · exact chk1979
    )

theorem profilesCheck (side : Bool) :
    (enumProfile side 13 0 35 7 10).all (profileOK2 side) = true := by
  have h : checkFrom side [] 13 0 35 7 10 = true := by
    cases side
    · exact chk1
    · exact chk1056
  simpa [checkFrom] using h

theorem paymentsCheck : ∀ k : Fin 23,
    payment false k.val * (width true k.val : ℤ) +
      payment true k.val * (width false k.val : ℤ) ≤
      slotBudget + anchorBudget * (isAnchor k.val : ℤ) + costBudget * (cost k.val : ℤ) := by decide +kernel

theorem costBudget_nonneg : 0 ≤ costBudget := by decide +kernel

theorem finalBudget : 25 * (base false + base true) + 13 * slotBudget +
    7 * anchorBudget + 10 * costBudget < (80000 : ℤ) := by decide +kernel

theorem enumProfile_complete (side : Bool) (n lo cap acap ccap : ℕ) (p : List ℕ)
    (hn : p.length ≤ n) (hlo : ∀ k ∈ p, lo ≤ k ∧ k < 23)
    (hs : p.Pairwise (· ≤ ·)) (hc : widths side p ≤ cap)
    (hA : tally isAnchor p ≤ acap) (hC : tally cost p ≤ ccap) :
    p ∈ enumProfile side n lo cap acap ccap := by
  induction n generalizing p lo cap acap ccap with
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
      have hA' : isAnchor k + tally isAnchor tail ≤ acap := hA
      have hC' : cost k + tally cost tail ≤ ccap := hC
      simp only [enumProfile, List.mem_cons, List.mem_flatMap, List.mem_range'_1, List.mem_map]
      right
      refine ⟨k, ⟨hk.1, by omega⟩, ?_⟩
      rw [if_pos ⟨by omega, by omega, by omega⟩]
      apply List.mem_map.mpr
      exact ⟨tail, ih k (cap-width side k) (acap - isAnchor k) (ccap - cost k) tail (by simpa using hn)
        (fun j hj => ⟨hpair.1 j hj, (hlo j (by simp [hj])).2⟩) hpair.2 (by omega) (by omega) (by omega), rfl⟩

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
    (hw : widths (!side) q ≤ 35) :
    minCharge side p r ≤ signedCharge side q := by
  rw [minCharge, ite_eq_right (by omega)]
  apply foldr_min_mem
  refine List.mem_map.mpr ⟨(q.length, signedCharge side q), List.mem_filter.mpr ⟨?_, by simp [hl]⟩, rfl⟩
  exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨List.mem_sublists.mpr hsub, by simp [hw]⟩, rfl⟩

theorem full_bound (side : Bool) (p rs : List ℕ)
    (hlen : p.length ≤ 13) (hb : ∀ k ∈ p, k < 23) (hs : p.Pairwise (· ≤ ·))
    (hw₁ : 20 ≤ widths side p) (hw₂ : widths side p ≤ 35)
    (ha : tally isAnchor p ≤ 7) (hc : tally cost p ≤ 10)
    (he : rs.sum = widths side p - 20) (hpos : ∀ r ∈ rs, 0 < r)
    (hp0 : profileOK side p = true) :
    1000 * score rs.sum (tally (fun r => r*r) rs) ≤
      ((base side + (p.map (payment side)).sum + (rs.map (minCharge side p)).sum : ℤ) : ℝ) := by
  have hp := hp0
  have hh : 20 ≤ widths side p ∧ tally isAnchor p ≤ 7 ∧ tally cost p ≤ 10 := ⟨hw₁, ha, hc⟩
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

theorem tier2_bound (side : Bool) (p rs : List ℕ) (hpos : ∀ r ∈ rs, 0 < r)
    (h2 : scoreOK rs.sum (rs.sum * rs.sum)
      (base side + (p.map (payment side)).sum + ((rs.sum : ℕ) : ℤ) * ratioMin side p rs.sum) = true) :
    1000 * score rs.sum (tally (fun r => r*r) rs) ≤
      ((base side + (p.map (payment side)).sum + (rs.map (minCharge side p)).sum : ℤ) : ℝ) := by
  have hmono := score_mono rs.sum (tally_sq_le rs)
  have hG := ratio_sum_le side p rs hpos
  calc 1000 * score rs.sum (tally (fun r => r*r) rs) ≤ 1000 * score rs.sum (rs.sum * rs.sum) := by
        linarith
    _ ≤ _ := scoreOK_sound h2
    _ ≤ _ := Int.cast_le.mpr (by linarith)

theorem tier1_bound (side : Bool) (p rs : List ℕ) (hw₂ : widths side p ≤ 35)
    (he : rs.sum = widths side p - 20) (hpos : ∀ r ∈ rs, 0 < r)
    (h1 : worstAt side rs.sum ≤ base side + (p.map (payment side)).sum) :
    1000 * score rs.sum (tally (fun r => r*r) rs) ≤
      ((base side + (p.map (payment side)).sum + (rs.map (minCharge side p)).sum : ℤ) : ℝ) := by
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
  have hE : rs.sum < 16 := by omega
  have hw : scoreOK rs.sum (tally (fun r => r*r) ls) (worstAt side rs.sum + (ls.map (lowAt side)).sum) = true :=
    worstCheck side ⟨rs.sum, hE⟩ ls hx
  have hsc := scoreOK_sound hw
  have hq : tally (fun r => r*r) ls = tally (fun r => r*r) rs := by
    unfold tally
    exact (hperm.map _).sum_eq
  rw [hq] at hsc
  have hlow : (ls.map (lowAt side)).sum ≤ (ls.map (minCharge side p)).sum :=
    List.sum_le_sum (fun r _ => lowAt_le_minCharge side p r)
  have h3 : (ls.map (minCharge side p)).sum = (rs.map (minCharge side p)).sum := (hperm.map _).sum_eq
  have h4 : ((worstAt side rs.sum + (ls.map (lowAt side)).sum : ℤ) : ℝ) ≤
      ((base side + (p.map (payment side)).sum + (rs.map (minCharge side p)).sum : ℤ) : ℝ) :=
    Int.cast_le.mpr (by linarith)
  exact hsc.trans h4

theorem profile_bound (side : Bool) (p rs : List ℕ)
    (hlen : p.length ≤ 13) (hb : ∀ k ∈ p, k < 23) (hs : p.Pairwise (· ≤ ·))
    (hw₁ : 20 ≤ widths side p) (hw₂ : widths side p ≤ 35)
    (ha : tally isAnchor p ≤ 7) (hc : tally cost p ≤ 10)
    (he : rs.sum = widths side p - 20) (hpos : ∀ r ∈ rs, 0 < r) :
    1000 * score rs.sum (tally (fun r => r*r) rs) ≤
      ((base side + (p.map (payment side)).sum + (rs.map (minCharge side p)).sum : ℤ) : ℝ) := by
  have hprof := enumProfile_complete side 13 0 35 7 10 p hlen (fun k hk => ⟨Nat.zero_le _, hb k hk⟩) hs hw₂ ha hc
  have hp2 := List.all_eq_true.mp (profilesCheck side) p hprof
  have hh : 20 ≤ widths side p ∧ tally isAnchor p ≤ 7 ∧ tally cost p ≤ 10 := ⟨hw₁, ha, hc⟩
  rw [profileOK2, if_pos hh] at hp2
  simp only [Bool.or_eq_true] at hp2
  rcases hp2 with hq | hfull
  · simp only [quickOK, Bool.or_eq_true, decide_eq_true_eq] at hq
    rw [← he] at hq
    rcases hq with h1 | h2
    · exact tier1_bound side p rs hw₂ he hpos h1
    · exact tier2_bound side p rs hpos h2
  · exact full_bound side p rs hlen hb hs hw₁ hw₂ ha hc he hpos hfull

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
      (32 ≤ r.val*c.val → ∃ s : Fin 23, width false s.val = r.val ∧ width true s.val = c.val) := by
  decide +kernel

theorem classify (B : Ix → Ix → Bool) (R C : Rects)
    (hB : WellSpaced B) (hD : WellSpaced (dual B)) (hc : GoodCover B R C)
    (k : Fin 13) (ha : area R C k ≤ 44) :
    (area R C k = 44 ∨ area R C k ≤ 42) ∧
      (32 ≤ area R C k → ∃ s : Fin 23,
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

theorem anchor_cost_check : ∀ k : Fin 23,
    isAnchor k.val = (if width false k.val * width true k.val = 44 then 1 else 0) ∧
    cost k.val = ((if width false k.val * width true k.val = 44 then 44 else 42) -
      width false k.val * width true k.val) := by decide +kernel

abbrev K := Fin 13
abbrev Sh := K → Fin 23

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
    (sig sh p).length ≤ 13 ∧ (∀ n ∈ sig sh p, n < 23) ∧ (sig sh p).Pairwise (· ≤ ·) := by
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
    (he : ∀ i, exSum B P Q i ≤ 15) (he' : ∀ i, exSum (dual B) Q P i ≤ 15)
    (ha : (∑ k, isAnchor (sh k).val) = 7) (hb : (∑ k, cost (sh k).val) ≤ 10)
    (i : Ix) :
    1000 * score (exSum B P Q i) (exQuad B P Q i) ≤ (vertexCredit side sh B P Q i : ℝ) := by
  let p := localSig sh P i
  let z := excess B P Q i
  let ls := positiveCells z
  let rs := ls.map z
  have hp : p.length ≤ 13 ∧ (∀ k ∈ p, k < 23) ∧ p.Pairwise (· ≤ ·) :=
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
        have hwc : widths (!side) (cellSig sh P Q i j) ≤ 35 := by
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
    (h4 : (Finset.univ.filter (fun k => area R C k = 44)).card = 7) : False := by
  let cap : K → ℕ := fun k => if area R C k = 44 then 44 else 42
  have hcap (k : K) : area R C k ≤ cap k := by
    rcases (classify B R C hB hD hc k (ha k)).1 with h | h
    · simp [cap, h]
    · have hn : area R C k ≠ 44 := by omega
      simpa [cap, hn] using h
  have hbase : (∑ k, cap k) = 560 := by
    have h (k : K) : cap k = 42 + 2 * (if area R C k = 44 then 1 else 0) := by
      unfold cap
      split <;> simp_all
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, h4,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    decide
  have hs : (∑ k, area R C k) ≤ 560 := hbase ▸ Finset.sum_le_sum (fun k _ => hcap k)
  have hx := area_split B R C hB hc
  have hm : (∑ i, exSum B R C i) ≤ 60 := by omega
  obtain ⟨hl, hr⟩ := high_control B R C hB hc hm
  let hc' := dual_cover B R C hc
  have hs' : (∑ k, area C R k) = ∑ k, area R C k := by simp [area, Nat.mul_comm]
  have hx' := area_split (dual B) C R hD hc'
  rw [hs'] at hx'
  have hm' : (∑ i, exSum (dual B) C R i) ≤ 60 := by omega
  obtain ⟨_, hr'⟩ := high_control (dual B) C R hD hc' hm'
  have hspent : (∑ k, (cap k - area R C k)) ≤ 10 := by
    have hh : (∑ k, area R C k) + (∑ k, (cap k - area R C k)) = 560 := by
      rw [← Finset.sum_add_distrib, ← hbase]
      exact Finset.sum_congr rfl (fun k _ => Nat.add_sub_of_le (hcap k))
    omega
  have hlarge (k : K) : 32 ≤ area R C k := by
    have hh : cap k - area R C k ≤ ∑ k, (cap k - area R C k) :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (cap j - area R C j)) (Finset.mem_univ k)
    have hck : 42 ≤ cap k := by unfold cap; split <;> omega
    omega
  choose sh hw using (fun k => (classify B R C hB hD hc k (ha k)).2 (hlarge k))
  have harea (k : K) : width false (sh k).val * width true (sh k).val = area R C k := by
    rw [(hw k).1, (hw k).2, area]
  have hshA : (∑ k, isAnchor (sh k).val) = 7 := by
    have hpt (k : K) : isAnchor (sh k).val = if area R C k = 44 then 1 else 0 := by
      have hh := (anchor_cost_check (sh k)).1
      by_cases h : area R C k = 44
      · rw [ite_eq_left h]
        simpa only [ite_eq_left ((harea k).trans h)] using hh
      · rw [ite_eq_right h]
        have hn : width false (sh k).val * width true (sh k).val ≠ 44 := fun h' => h ((harea k).symm.trans h')
        simpa only [ite_eq_right hn] using hh
    simp_rw [hpt, ← Finset.card_filter, h4]
  have hshC : (∑ k, cost (sh k).val) ≤ 10 := by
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
  have hshAI : (∑ k, (isAnchor (sh k).val : ℤ)) = 7 := by exact_mod_cast hshA
  have hshCI : (∑ k, (cost (sh k).val : ℤ)) ≤ 10 := by exact_mod_cast hshC
  have hpay : (∑ k, (payment false (sh k).val * ((C k).card : ℤ) +
      payment true (sh k).val * ((R k).card : ℤ))) ≤
      13 * slotBudget + 7 * anchorBudget + 10 * costBudget := by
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
    (h4 : (Finset.univ.filter (fun k => (R k).card * (C k).card = 44)).card = 7) : False := by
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

end AG25.Tier7


theorem AG25.Tier7 : (∀ (t : Fin 6) (R : Fin 13 → Finset (Fin 25)) (C : Fin 13 → Finset (Fin 30)), (∀ (k : Fin 13) (i : Fin 25), (i ∈ R k ↔ ∀ j ∈ C k, ((([34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688] : List ℕ).getD i.val 0).testBit j.val = false))) → (∀ (k : Fin 13) (j : Fin 30), (j ∈ C k ↔ (j.val / 5 ≠ t.val ∧ ∀ i ∈ R k, ((([34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688] : List ℕ).getD i.val 0).testBit j.val = false)))) → (∀ (i : Fin 25) (j : Fin 30), j.val / 5 ≠ t.val → ((([34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688] : List ℕ).getD i.val 0).testBit j.val = false) → ∃ k : Fin 13, i ∈ R k ∧ j ∈ C k) → (∀ k : Fin 13, (R k).card * (C k).card ≤ 44) → (Finset.univ.filter (fun k : Fin 13 => (R k).card * (C k).card = 44)).card ≠ 7) := by
  intro t R C hR hC hcover ha h4
  exact AG25.Tier7.raw_impossible t R C
    (fun k i hi => (hR k i).1 hi) (fun k j hj => ((hC k j).1 hj).1) hcover ha h4

#print axioms AG25.Tier7
