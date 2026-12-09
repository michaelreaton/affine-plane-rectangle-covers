import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171528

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
    ∀ e : Fin 55, scoreOK e.val (e.val*e.val) (806 * (e.val : ℤ)) = true := by decide +kernel

theorem high_check : ∀ e : Fin 55, 9 ≤ e.val →
    scoreOK e.val (e.val*e.val) (39999 - 806 * (54 - (e.val : ℤ))) = true := by decide +kernel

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
    (hc : GoodCover B R C) (hw : (∑ i, exSum B R C i) ≤ 54) :
    50 ≤ (∑ i, exSum B R C i) ∧ ∀ i, exSum B R C i ≤ 8 := by
  let e := exSum B R C
  let q := exQuad B R C
  have he54 (i : Ix) : e i ≤ 54 :=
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
    have hi9 : 9 ≤ e i := by dsimp [e]; omega
    have hs := scoreOK_sound (high_check ⟨e i, by have := he54 i; omega⟩ hi9)
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hs
    have hh : ∀ j : Ix, 1000 * score (e j) (q j) ≤ 806 * (e j : ℝ) -
        (if j = i then 3525 else 0) := by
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
    have hw' : ((∑ i, e i : ℕ) : ℝ) ≤ 54 := by exact_mod_cast hw
    linarith

def shapes : List (ℕ × ℕ) := [(4, 11), (11, 4), (6, 7), (7, 6), (4, 10), (10, 4), (5, 8), (8, 5), (3, 13), (13, 3)]

def coeffs : List ℤ := [-12880, 2576, 7210, 3865, 4509, 2576, 7085, 3543, 5153, 2230, 8374, -12880, 7210, 2576, 4509, 3865, 7085, 2576, 5153, 3543, 8374, 2230, 54112, 3076, 0]

def chargeCode (code : ℕ) : ℤ :=
  if code < 16785408 then
    if code < 73728 then
      if code < 8208 then
        if code < 1024 then
          if code < 288 then
            if code < 33 then
              if code == 18 then (-580) else 0
            else
              if code < 273 then
                if code == 33 then (-100) else 0
              else
                if code == 273 then (433) else 0
          else
            if code < 528 then
              if code < 513 then
                if code == 288 then (322) else 0
              else
                if code == 513 then (-322) else 0
            else
              if code < 768 then
                if code == 528 then (322) else 0
              else
                if code == 768 then (-370) else 0
        else
          if code < 4369 then
            if code < 4113 then
              if code < 4098 then
                if code == 1024 then (-977) else 0
              else
                if code == 4098 then (-322) else 0
            else
              if code < 4368 then
                if code == 4113 then (-197) else 0
              else
                if code == 4368 then (284) else 0
          else
            if code < 4864 then
              if code < 4608 then
                if code == 4369 then (1009) else 0
              else
                if code == 4608 then (-175) else 0
            else
              if code < 8193 then
                if code == 4864 then (844) else 0
              else
                if code == 8193 then (-322) else 0
      else
        if code < 65568 then
          if code < 12288 then
            if code < 8448 then
              if code == 8208 then (322) else 0
            else
              if code < 8704 then
                if code == 8448 then (222) else 0
              else
                if code == 8704 then (538) else 0
          else
            if code < 16384 then
              if code < 12544 then
                if code == 12288 then (370) else 0
              else
                if code == 12544 then (-844) else 0
            else
              if code < 65553 then
                if code == 16384 then (977) else 0
              else
                if code == 65553 then (322) else 0
        else
          if code < 66064 then
            if code < 65808 then
              if code < 65793 then
                if code == 65568 then (-322) else 0
              else
                if code == 65793 then (-322) else 0
            else
              if code < 66048 then
                if code == 65808 then (-322) else 0
              else
                if code == 66048 then (-322) else 0
          else
            if code < 69648 then
              if code < 69633 then
                if code == 66064 then (-1324) else 0
              else
                if code == 69633 then (-322) else 0
            else
              if code < 69904 then
                if code == 69648 then (-197) else 0
              else
                if code == 69904 then (1083) else 0
    else
      if code < 1114113 then
        if code < 1048848 then
          if code < 131328 then
            if code < 77824 then
              if code == 73728 then (-322) else 0
            else
              if code < 131088 then
                if code == 77824 then (-1324) else 0
              else
                if code == 131088 then (-866) else 0
          else
            if code < 1048578 then
              if code < 135168 then
                if code == 131328 then (-322) else 0
              else
                if code == 135168 then (-322) else 0
            else
              if code < 1048833 then
                if code == 1048578 then (-580) else 0
              else
                if code == 1048833 then (544) else 0
        else
          if code < 1052688 then
            if code < 1049344 then
              if code < 1049088 then
                if code == 1048848 then (322) else 0
              else
                if code == 1049088 then (322) else 0
            else
              if code < 1052673 then
                if code == 1049344 then (1324) else 0
              else
                if code == 1052673 then (819) else 0
          else
            if code < 1056768 then
              if code < 1052929 then
                if code == 1052688 then (322) else 0
              else
                if code == 1052929 then (864) else 0
            else
              if code < 1056769 then
                if code == 1056768 then (322) else 0
              else
                if code == 1056769 then (1075) else 0
      else
        if code < 2101248 then
          if code < 1118464 then
            if code < 1114368 then
              if code < 1114128 then
                if code == 1114113 then (322) else 0
              else
                if code == 1114128 then (-322) else 0
            else
              if code < 1114624 then
                if code == 1114368 then (-322) else 0
              else
                if code == 1114624 then (-1324) else 0
          else
            if code < 2097153 then
              if code < 1122304 then
                if code == 1118464 then (1195) else 0
              else
                if code == 1122304 then (-860) else 0
            else
              if code < 2097408 then
                if code == 2097153 then (866) else 0
              else
                if code == 2097408 then (322) else 0
        else
          if code < 16777728 then
            if code < 16777248 then
              if code < 16777233 then
                if code == 2101248 then (322) else 0
              else
                if code == 16777233 then (-322) else 0
            else
              if code < 16777488 then
                if code == 16777248 then (322) else 0
              else
                if code == 16777488 then (-197) else 0
          else
            if code < 16781328 then
              if code < 16777744 then
                if code == 16777728 then (322) else 0
              else
                if code == 16777744 then (1225) else 0
            else
              if code < 16781824 then
                if code == 16781328 then (644) else 0
              else
                if code == 16781824 then (528) else 0
  else
    if code < 268509184 then
      if code < 33558528 then
        if code < 17825808 then
          if code < 16842768 then
            if code < 16785664 then
              if code == 16785408 then (-222) else 0
            else
              if code < 16789504 then
                if code == 16785664 then (770) else 0
              else
                if code == 16789504 then (-538) else 0
          else
            if code < 16846864 then
              if code < 16846848 then
                if code == 16842768 then (-322) else 0
              else
                if code == 16846848 then (-544) else 0
            else
              if code < 17825793 then
                if code == 16846864 then (-1213) else 0
              else
                if code == 17825793 then (819) else 0
        else
          if code < 33554433 then
            if code < 17829888 then
              if code < 17826304 then
                if code == 17825808 then (322) else 0
              else
                if code == 17826304 then (1356) else 0
            else
              if code < 17830144 then
                if code == 17829888 then (322) else 0
              else
                if code == 17830144 then (1485) else 0
          else
            if code < 33554688 then
              if code < 33554448 then
                if code == 33554433 then (322) else 0
              else
                if code == 33554448 then (-222) else 0
            else
              if code < 33554704 then
                if code == 33554688 then (322) else 0
              else
                if code == 33554704 then (-873) else 0
      else
        if code < 268439553 then
          if code < 268435473 then
            if code < 33562624 then
              if code < 33558544 then
                if code == 33558528 then (322) else 0
              else
                if code == 33558544 then (1225) else 0
            else
              if code < 268435458 then
                if code == 33562624 then (850) else 0
              else
                if code == 268435458 then (-322) else 0
          else
            if code < 268435968 then
              if code < 268435713 then
                if code == 268435473 then (-445) else 0
              else
                if code == 268435713 then (-322) else 0
            else
              if code < 268436224 then
                if code == 268435968 then (222) else 0
              else
                if code == 268436224 then (-699) else 0
        else
          if code < 268500993 then
            if code < 268443649 then
              if code < 268443648 then
                if code == 268439553 then (197) else 0
              else
                if code == 268443648 then (-322) else 0
            else
              if code < 268443904 then
                if code == 268443649 then (538) else 0
              else
                if code == 268443904 then (-528) else 0
          else
            if code < 268501248 then
              if code < 268501008 then
                if code == 268500993 then (-322) else 0
              else
                if code == 268501008 then (-819) else 0
            else
              if code < 268505344 then
                if code == 268501248 then (-322) else 0
              else
                if code == 268505344 then (-1485) else 0
    else
      if code < 536871424 then
        if code < 285212928 then
          if code < 269484289 then
            if code < 269484033 then
              if code == 268509184 then (-1356) else 0
            else
              if code < 269484288 then
                if code == 269484033 then (-445) else 0
              else
                if code == 269484288 then (544) else 0
          else
            if code < 285212688 then
              if code < 285212673 then
                if code == 269484289 then (1213) else 0
              else
                if code == 285212673 then (383) else 0
            else
              if code < 285212689 then
                if code == 285212688 then (-383) else 0
              else
                if code == 285212689 then (-1163) else 0
        else
          if code < 536870913 then
            if code < 285216768 then
              if code < 285213184 then
                if code == 285212928 then (322) else 0
              else
                if code == 285213184 then (670) else 0
            else
              if code < 285220864 then
                if code == 285216768 then (-322) else 0
              else
                if code == 285220864 then (-670) else 0
          else
            if code < 536871168 then
              if code < 536870928 then
                if code == 536870913 then (222) else 0
              else
                if code == 536870928 then (-322) else 0
            else
              if code < 536871169 then
                if code == 536871168 then (-322) else 0
              else
                if code == 536871169 then (538) else 0
      else
        if code < 4294971648 then
          if code < 4294967328 then
            if code < 536875009 then
              if code < 536875008 then
                if code == 536871424 then (1052) else 0
              else
                if code == 536875008 then (-322) else 0
            else
              if code < 4294967313 then
                if code == 536875009 then (873) else 0
              else
                if code == 4294967313 then (-693) else 0
          else
            if code < 4294967808 then
              if code < 4294967568 then
                if code == 4294967328 then (-530) else 0
              else
                if code == 4294967568 then (433) else 0
            else
              if code < 4294971408 then
                if code == 4294967808 then (-25) else 0
              else
                if code == 4294971408 then (-197) else 0
        else
          if code < 68719477248 then
            if code < 68719476753 then
              if code < 68719476738 then
                if code == 4294971648 then (-25) else 0
              else
                if code == 68719476738 then (530) else 0
            else
              if code < 68719476993 then
                if code == 68719476753 then (693) else 0
              else
                if code == 68719476993 then (197) else 0
          else
            if code < 68719481088 then
              if code < 68719480833 then
                if code == 68719477248 then (530) else 0
              else
                if code == 68719480833 then (222) else 0
            else
              if code < 68719484928 then
                if code == 68719481088 then (25) else 0
              else
                if code == 68719484928 then (25) else 0

def width (side : Bool) (k : ℕ) : ℕ :=
  let ab := shapes.getD k (0,0)
  if side then ab.2 else ab.1

def isAnchor (k : ℕ) : ℕ := if k < 2 then 1 else 0
def cost (k : ℕ) : ℕ := if k < 4 then 0 else if k < 8 then 2 else 3

def tally (f : ℕ → ℕ) (xs : List ℕ) : ℕ := (xs.map f).sum
def widths (side : Bool) : List ℕ → ℕ := tally (width side)

def base (side : Bool) : ℤ := coeffs.getD (if side then 11 else 0) 0
def payment (side : Bool) (k : ℕ) : ℤ := coeffs.getD ((if side then 12 else 1) + k) 0
def slotBudget : ℤ := coeffs.getD 22 0
def anchorBudget : ℤ := coeffs.getD 23 0

def charge (xs : List ℕ) : ℤ :=
  let code := (xs.map (fun k => (16 : ℕ)^k)).sum
  chargeCode code

def signedCharge (side : Bool) (xs : List ℕ) : ℤ :=
  if side then charge xs else -charge xs

def minCharge (side : Bool) (p : List ℕ) (r : ℕ) : ℤ :=
  if r ≤ 1 then 0 else
    ((p.sublists.filter (fun q => decide (q.length = r+1 ∧ widths (!side) q ≤ 28))).map
      (signedCharge side)).foldr min 100000

def enumProfile (side : Bool) : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | n + 1, lo, cap =>
      [] :: (List.range' lo (10-lo)).flatMap (fun k =>
        if width side k ≤ cap then (enumProfile side n k (cap-width side k)).map (List.cons k)
        else [])

def parts : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, e, _ => if e = 0 then [[]] else []
  | n+1, e, lo => if e = 0 then [[]] else
      (List.range' lo (e+1-lo)).flatMap (fun k => (parts n (e-k) k).map (List.cons k))

def profileOK (side : Bool) (p : List ℕ) : Bool :=
  let s := widths side p
  if 20 ≤ s ∧ tally isAnchor p ≤ 4 ∧ tally cost p ≤ 4 then
    let e := s-20
    (parts e e 1).all (fun qs =>
      scoreOK e (tally (fun r => r*r) qs)
        (base side + (p.map (payment side)).sum + (qs.map (minCharge side p)).sum))
  else true

def checkBranch (side : Bool) (k : ℕ) : Bool :=
  if width side k ≤ 28 then
    ((enumProfile side 12 k (28 - width side k)).map (List.cons k)).all (profileOK side)
  else true


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkFalse0 : checkBranch false 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkFalse1 : checkBranch false 1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkFalse2 : checkBranch false 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkFalse3 : checkBranch false 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkFalse4 : checkBranch false 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkFalse5 : checkBranch false 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkFalse6 : checkBranch false 6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkFalse7 : checkBranch false 7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkFalse8 : checkBranch false 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkFalse9 : checkBranch false 9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkTrue0 : checkBranch true 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkTrue1 : checkBranch true 1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkTrue2 : checkBranch true 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkTrue3 : checkBranch true 3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkTrue4 : checkBranch true 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkTrue5 : checkBranch true 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkTrue6 : checkBranch true 6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkTrue7 : checkBranch true 7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkTrue8 : checkBranch true 8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkTrue9 : checkBranch true 9 = true := by
  decide +kernel

theorem branchCheck (side : Bool) (i : Fin 10) : checkBranch side i.val = true := by
  cases side
  · fin_cases i
    · exact checkFalse0
    · exact checkFalse1
    · exact checkFalse2
    · exact checkFalse3
    · exact checkFalse4
    · exact checkFalse5
    · exact checkFalse6
    · exact checkFalse7
    · exact checkFalse8
    · exact checkFalse9
  · fin_cases i
    · exact checkTrue0
    · exact checkTrue1
    · exact checkTrue2
    · exact checkTrue3
    · exact checkTrue4
    · exact checkTrue5
    · exact checkTrue6
    · exact checkTrue7
    · exact checkTrue8
    · exact checkTrue9

theorem profilesCheck (side : Bool) :
    (enumProfile side 13 0 28).all (profileOK side) = true := by
  change (_ :: _).all _ = _
  rw [List.all_cons, Bool.and_eq_true]
  refine ⟨rfl, List.all_eq_true.mpr ?_⟩
  intro p hp
  obtain ⟨k, hk, hp⟩ := List.mem_flatMap.mp hp
  have hk' : k < 10 := by simpa using hk
  have h := branchCheck side ⟨k,hk'⟩
  by_cases hw : width side k ≤ 28
  · rw [checkBranch, ite_eq_left hw] at h
    rw [ite_eq_left hw] at hp
    exact List.all_eq_true.mp h p hp
  · simp [hw] at hp

theorem paymentsCheck : ∀ k : Fin 10,
    payment false k.val * (width true k.val : ℤ) +
      payment true k.val * (width false k.val : ℤ) ≤
      slotBudget + anchorBudget * (isAnchor k.val : ℤ) := by decide +kernel

theorem finalBudget : 25 * (base false + base true) + 13 * slotBudget +
    4 * anchorBudget < (80000 : ℤ) := by decide +kernel

theorem enumProfile_complete (side : Bool) (n lo cap : ℕ) (p : List ℕ)
    (hn : p.length ≤ n) (hlo : ∀ k ∈ p, lo ≤ k ∧ k < 10)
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
    (hw : widths (!side) q ≤ 28) :
    minCharge side p r ≤ signedCharge side q := by
  rw [minCharge, ite_eq_right (by omega)]
  apply foldr_min_mem
  exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨List.mem_sublists.mpr hsub, by simp [hl, hw]⟩, rfl⟩

theorem profile_bound (side : Bool) (p rs : List ℕ)
    (hlen : p.length ≤ 13) (hb : ∀ k ∈ p, k < 10) (hs : p.Pairwise (· ≤ ·))
    (hw₁ : 20 ≤ widths side p) (hw₂ : widths side p ≤ 28)
    (ha : tally isAnchor p ≤ 4) (hc : tally cost p ≤ 4)
    (he : rs.sum = widths side p - 20) (hpos : ∀ r ∈ rs, 0 < r) :
    1000 * score rs.sum (tally (fun r => r*r) rs) ≤
      ((base side + (p.map (payment side)).sum + (rs.map (minCharge side p)).sum : ℤ) : ℝ) := by
  have hprof := enumProfile_complete side 13 0 28 p hlen (fun k hk => ⟨Nat.zero_le _, hb k hk⟩) hs hw₂
  have hp := List.all_eq_true.mp (profilesCheck side) p hprof
  have hh : 20 ≤ widths side p ∧ tally isAnchor p ≤ 4 ∧ tally cost p ≤ 4 := ⟨hw₁, ha, hc⟩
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
      (38 ≤ r.val*c.val → ∃ s : Fin 10, width false s.val = r.val ∧ width true s.val = c.val) := by
  decide +kernel

theorem classify (B : Ix → Ix → Bool) (R C : Rects)
    (hB : WellSpaced B) (hD : WellSpaced (dual B)) (hc : GoodCover B R C)
    (k : Fin 13) (ha : area R C k ≤ 44) :
    (area R C k = 44 ∨ area R C k ≤ 42) ∧
      (38 ≤ area R C k → ∃ s : Fin 10,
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

theorem anchor_cost_check : ∀ k : Fin 10,
    isAnchor k.val = (if width false k.val * width true k.val = 44 then 1 else 0) ∧
    cost k.val = ((if width false k.val * width true k.val = 44 then 44 else 42) -
      width false k.val * width true k.val) := by decide +kernel

abbrev K := Fin 13
abbrev Sh := K → Fin 10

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
    (sig sh p).length ≤ 13 ∧ (∀ n ∈ sig sh p, n < 10) ∧ (sig sh p).Pairwise (· ≤ ·) := by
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
    (he : ∀ i, exSum B P Q i ≤ 8) (he' : ∀ i, exSum (dual B) Q P i ≤ 8)
    (ha : (∑ k, isAnchor (sh k).val) = 4) (hb : (∑ k, cost (sh k).val) ≤ 4)
    (i : Ix) :
    1000 * score (exSum B P Q i) (exQuad B P Q i) ≤ (vertexCredit side sh B P Q i : ℝ) := by
  let p := localSig sh P i
  let z := excess B P Q i
  let ls := positiveCells z
  let rs := ls.map z
  have hp : p.length ≤ 13 ∧ (∀ k ∈ p, k < 10) ∧ p.Pairwise (· ≤ ·) :=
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
        have hwc : widths (!side) (cellSig sh P Q i j) ≤ 28 := by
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
    (h4 : (Finset.univ.filter (fun k => area R C k = 44)).card = 4) : False := by
  let cap : K → ℕ := fun k => if area R C k = 44 then 44 else 42
  have hcap (k : K) : area R C k ≤ cap k := by
    rcases (classify B R C hB hD hc k (ha k)).1 with h | h
    · simp [cap, h]
    · have hn : area R C k ≠ 44 := by omega
      simpa [cap, hn] using h
  have hbase : (∑ k, cap k) = 554 := by
    have h (k : K) : cap k = 42 + 2 * (if area R C k = 44 then 1 else 0) := by
      unfold cap
      split <;> simp_all
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, h4,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    decide
  have hs : (∑ k, area R C k) ≤ 554 := hbase ▸ Finset.sum_le_sum (fun k _ => hcap k)
  have hx := area_split B R C hB hc
  have hm : (∑ i, exSum B R C i) ≤ 54 := by omega
  obtain ⟨hl, hr⟩ := high_control B R C hB hc hm
  let hc' := dual_cover B R C hc
  have hs' : (∑ k, area C R k) = ∑ k, area R C k := by simp [area, Nat.mul_comm]
  have hx' := area_split (dual B) C R hD hc'
  rw [hs'] at hx'
  have hm' : (∑ i, exSum (dual B) C R i) ≤ 54 := by omega
  obtain ⟨_, hr'⟩ := high_control (dual B) C R hD hc' hm'
  have hspent : (∑ k, (cap k - area R C k)) ≤ 4 := by
    have hh : (∑ k, area R C k) + (∑ k, (cap k - area R C k)) = 554 := by
      rw [← Finset.sum_add_distrib, ← hbase]
      exact Finset.sum_congr rfl (fun k _ => Nat.add_sub_of_le (hcap k))
    omega
  have hlarge (k : K) : 38 ≤ area R C k := by
    have hh : cap k - area R C k ≤ ∑ k, (cap k - area R C k) :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (cap j - area R C j)) (Finset.mem_univ k)
    have hck : 42 ≤ cap k := by unfold cap; split <;> omega
    omega
  choose sh hw using (fun k => (classify B R C hB hD hc k (ha k)).2 (hlarge k))
  have harea (k : K) : width false (sh k).val * width true (sh k).val = area R C k := by
    rw [(hw k).1, (hw k).2, area]
  have hshA : (∑ k, isAnchor (sh k).val) = 4 := by
    have hpt (k : K) : isAnchor (sh k).val = if area R C k = 44 then 1 else 0 := by
      have hh := (anchor_cost_check (sh k)).1
      by_cases h : area R C k = 44
      · rw [ite_eq_left h]
        simpa only [ite_eq_left ((harea k).trans h)] using hh
      · rw [ite_eq_right h]
        have hn : width false (sh k).val * width true (sh k).val ≠ 44 := fun h' => h ((harea k).symm.trans h')
        simpa only [ite_eq_right hn] using hh
    simp_rw [hpt, ← Finset.card_filter, h4]
  have hshC : (∑ k, cost (sh k).val) ≤ 4 := by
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
  have hshAI : (∑ k, (isAnchor (sh k).val : ℤ)) = 4 := by exact_mod_cast hshA
  have hpay : (∑ k, (payment false (sh k).val * ((C k).card : ℤ) +
      payment true (sh k).val * ((R k).card : ℤ))) ≤
      13 * slotBudget + 4 * anchorBudget := by
    have ht := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => paymentsCheck (sh k))
    simp only [(hw _).1, (hw _).2, Finset.sum_add_distrib, ← Finset.mul_sum,
      hshAI, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
    rw [Finset.sum_add_distrib]
    exact ht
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
    (h4 : (Finset.univ.filter (fun k => (R k).card * (C k).card = 44)).card = 4) : False := by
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

end PEqualNP.Outside.L_meta_171528


theorem PEqualNP.Outside.L_meta_171528 : (∀ (t : Fin 6) (R : Fin 13 → Finset (Fin 25)) (C : Fin 13 → Finset (Fin 30)), (∀ (k : Fin 13) (i : Fin 25), (i ∈ R k ↔ ∀ j ∈ C k, ((([34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688] : List ℕ).getD i.val 0).testBit j.val = false))) → (∀ (k : Fin 13) (j : Fin 30), (j ∈ C k ↔ (j.val / 5 ≠ t.val ∧ ∀ i ∈ R k, ((([34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688] : List ℕ).getD i.val 0).testBit j.val = false)))) → (∀ (i : Fin 25) (j : Fin 30), j.val / 5 ≠ t.val → ((([34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688] : List ℕ).getD i.val 0).testBit j.val = false) → ∃ k : Fin 13, i ∈ R k ∧ j ∈ C k) → (∀ k : Fin 13, (R k).card * (C k).card ≤ 44) → (Finset.univ.filter (fun k : Fin 13 => (R k).card * (C k).card = 44)).card ≠ 4) := by
  intro t R C hR hC hcover ha h4
  exact PEqualNP.Outside.L_meta_171528.raw_impossible t R C
    (fun k i hi => (hR k i).1 hi) (fun k j hj => ((hC k j).1 hj).1) hcover ha h4
