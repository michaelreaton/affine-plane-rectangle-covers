import AG25All.A0
import AG25All.A1
import AG25All.A2
import AG25All.A3
import AG25All.A4
import AG25All.A5
import AG25All.A6
import T7.Main
import T8.Main
import T9.Main
import T10.Main
import T11.Main
import T12.Main
import T13.Main

/-- No 13-cover of the zeros of the AG(2,5) 25×25 five-direction non-incidence matrix by maximal all-zero
rectangles of area at most 44, whatever the number of area-44 rectangles (the cases a = 0..13 combined). -/
theorem AG25.CappedAll : (∀ (t : Fin 6) (R : Fin 13 → Finset (Fin 25)) (C : Fin 13 → Finset (Fin 30)), (∀ (k : Fin 13) (i : Fin 25), (i ∈ R k ↔ ∀ j ∈ C k, ((([34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688] : List ℕ).getD i.val 0).testBit j.val = false))) → (∀ (k : Fin 13) (j : Fin 30), (j ∈ C k ↔ (j.val / 5 ≠ t.val ∧ ∀ i ∈ R k, ((([34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688] : List ℕ).getD i.val 0).testBit j.val = false)))) → (∀ (i : Fin 25) (j : Fin 30), j.val / 5 ≠ t.val → ((([34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688] : List ℕ).getD i.val 0).testBit j.val = false) → ∃ k : Fin 13, i ∈ R k ∧ j ∈ C k) → (∀ k : Fin 13, (R k).card * (C k).card ≤ 44) → False) := by
  intro t R C hR hC hcover ha
  have hle : (Finset.univ.filter (fun k : Fin 13 => (R k).card * (C k).card = 44)).card ≤ 13 :=
    (Finset.card_filter_le _ _).trans (by simp)
  generalize hn : (Finset.univ.filter (fun k : Fin 13 => (R k).card * (C k).card = 44)).card = n at hle
  interval_cases n
  · exact AG25.Capped0 t R C hR hC hcover ha hn
  · exact AG25.Capped1 t R C hR hC hcover ha hn
  · exact AG25.Capped2 t R C hR hC hcover ha hn
  · exact AG25.Capped3 t R C hR hC hcover ha hn
  · exact PEqualNP.Outside.L_meta_171528 t R C hR hC hcover ha hn
  · exact AG25.Capped5 t R C hR hC hcover ha hn
  · exact AG25.Capped6 t R C hR hC hcover ha hn
  · exact AG25.Tier7 t R C hR hC hcover ha hn
  · exact AG25.Tier8 t R C hR hC hcover ha hn
  · exact AG25.Tier9 t R C hR hC hcover ha hn
  · exact AG25.Tier10 t R C hR hC hcover ha hn
  · exact AG25.Tier11 t R C hR hC hcover ha hn
  · exact AG25.Tier12 t R C hR hC hcover ha hn
  · exact AG25.Tier13 t R C hR hC hcover ha hn

#print axioms AG25.CappedAll
