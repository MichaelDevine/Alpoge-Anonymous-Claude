import Proofs.IntermediateField.IntermediateFieldMvpolyLinearMapNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

theorem aux_lem_4941 : auxDef_2391 := by
  intro ⟨hC, hA⟩ h_step_36575 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy E l hL N u hN hu
  have := hx.closed
  have hm := hA.mean L Ω t ht
  obtain ⟨S, T, hS, hT, hST⟩ := hN.1
  have hu' : ∀ c, u ≠ algebraMap Ω F c := hu u (by simp)
  have h1 : (1 : F) ≠ u := fun h => hu' 1 (by simp [← h])
  have h0 : u ≠ 0 := by simpa using hu' 0
  obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := (hB.aux_sym_5632 F y hy _ _ (finset_lem_56 u).aux_sym_82).aux_sym_7810 _ _ hS.aux_sym_82
  obtain ⟨Q', h_step_14288, h_step_19344⟩ := (hB.aux_sym_5632 F y hy _ _ (finset_lem_56 u).aux_sym_82).aux_sym_7810 _ _ hT.aux_sym_82
  let i₀ : ({1, u} : Finset F) := ⟨1, by simp⟩
  let i₁ : ({1, u} : Finset F) := ⟨u, by simp⟩
  have hi : (Finset.univ : Finset ({1, u} : Finset F)) = {i₀, i₁} := by
    ext ⟨s, hs⟩
    simpa only [i₀, i₁, Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq] using hs
  have aux_sym_8036 : i₀ ≠ i₁ := fun h => h1 (congrArg Subtype.val h)
  refine ((((Q ∪ Q').image fun z => z i₁ / z i₀).finite_toSet).union
    (((h_step_36575 Ω F).2.2 u hu).1.preimage (algebraMap L Ω).injective.injOn)).subset fun c hc => by_contra fun hn => hc ?_
  rw [Set.mem_union, not_or] at hn
  let w : ({1, u} : Finset F) → L := fun s => if s = i₀ then -c else 1
  have hw : ∀ z ∈ Q ∪ Q', w ⬝ᵥ z ≠ 0 := fun z hz h => by
    rw [dotProduct, hi, Finset.sum_pair aux_sym_8036] at h
    simp only [w, if_pos, if_neg aux_sym_8036.symm] at h
    refine hn.1 (Finset.mem_image.2 ⟨z, hz, div_eq_of_eq_mul (fun h' => ?_) (by linear_combination h)⟩)
    have : z = 0 := funext fun s => by
      rcases Finset.mem_insert.1 (hi ▸ Finset.mem_univ s) with rfl | hs
      · exact h'
      · rw [Finset.mem_singleton.1 hs]
        simpa [h'] using h
    simp [this, aux_sym_1323, h_step_14288] at hz
  have e : u - aux_sym_2745 Ω c = ∑ s : ({1, u} : Finset F), aux_sym_2745 Ω (w s) * (s : F) := by
    rw [hi, Finset.sum_pair aux_sym_8036]
    simp only [w, if_pos, if_neg aux_sym_8036.symm, i₀, i₁, aux_sym_2745, map_neg, map_one]
    ring
  obtain ⟨a0, a1, a2⟩ := aux_sym_1492 w (fun z hz => hw z (Finset.mem_union_left _ hz)) _ e
  obtain ⟨-, -, a3⟩ := h_step_19344 w (fun z hz => hw z (Finset.mem_union_right _ hz)) _ e
  obtain ⟨s1, -, s2⟩ := (h_step_36575 Ω F).1 _ (finset_lem_56 u)
  have key : ∀ P ∈ (aux_decl_448 Ω (u - aux_sym_2745 Ω c) + aux_sym_3308 Ω {1, u}).support, P.aux_sym_61 (u - aux_sym_2745 Ω c) = 1 ∧ aux_sym_3308 Ω {1, u} P = 0 := by
    intro P hP
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, aux_sym_171 hC.fld_2726 a0] at hP
    have aux_sym_9003 := (P.aux_iff_lem_967 one_ne_zero).1 ((hC.aux_sym_3971 Ω F _ _).1 (s1 1 (by simp)) P)
    have aux_sym_6212 := (P.aux_iff_lem_967 h0).1 ((hC.aux_sym_3971 Ω F _ _).1 (s1 u (by simp)) P)
    have aux_sym_2337 : aux_sym_3308 Ω {1, u} P = 0 ∨ P.aux_sym_61 u = -aux_sym_3308 Ω {1, u} P := by
      obtain ⟨s, hs, -, h⟩ := (s2 P).2
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact Or.inl (by simpa [P.aux_lem_603 hC.aux_sym_7194] using h)
      · exact Or.inr (Finset.mem_singleton.1 hs ▸ h)
    have aux_sym_4882 : ¬2 ≤ P.aux_sym_61 (u - aux_sym_2745 Ω c) := fun h => hn.2 ⟨P, h⟩
    rw [P.aux_lem_603 hC.aux_sym_7194] at aux_sym_9003
    rcases lt_or_ge (P.aux_sym_61 u) 0 with h | h
    · have : P.aux_sym_61 (u - aux_sym_2745 Ω c) = P.aux_sym_61 u := by
        rcases eq_or_ne (algebraMap L Ω c) 0 with h' | h'
        · simp [aux_sym_2745, h']
        · rw [sub_eq_add_neg, P.aux_lem_25731 hC h0 (by rwa [P.aux_sym_285 hC.aux_sym_7194, hC.fld_124 Ω F P _ h'])]
      omega
    · have := (P.aux_iff_lem_967 a0).1 (P.aux_sym_3675 hC.aux_sym_7194 hC.aux_sym_3120 (Or.inr h) (P.aux_sym_1816 hC.fld_124 _))
      omega
  have e1 : aux_decl_448 Ω (u - aux_sym_2745 Ω c) + aux_sym_3308 Ω {1, u} = ∑ P ∈ (aux_decl_448 Ω (u - aux_sym_2745 Ω c) + aux_sym_3308 Ω {1, u}).support, Finsupp.single P 1 :=
    (Finsupp.sum_single _).symm.trans (Finset.sum_congr rfl fun P hP => by
      simp [aux_sym_171 hC.fld_2726 a0, key P hP])
  generalize (aux_decl_448 Ω (u - aux_sym_2745 Ω c) + aux_sym_3308 Ω {1, u}).support = Z at key e1
  refine ⟨Z, ⟨a0, ⟨w, e⟩, e1⟩, fun P hP => ⟨(key P hP).1, (key P hP).2, fun b => ?_⟩, ?_⟩
  · have aux_sym_9003 := (s2 P).1
    rw [(key P hP).2, eq_comm, neg_eq_zero] at aux_sym_9003
    rw [(hL.cl _ (finset_lem_56 u)).2, aux_decl_367, hi, aux_sym_9003]
    simpa [i₀, i₁, P.aux_lem_319 hC, P.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (Or.inr (key P hP).1.ge)]
      using b.alg_hom_le_lem c
  rw [show aux_sym_6598 Ω (fun s : ({1, u} : Finset F) => (s : F)) = aux_sym_3308 Ω {1, u} from rfl, e1, AuxNs112.finsupp_sum_eq_of_finset_lem_10] at a2 a3
  obtain ⟨d1, d2⟩ := hL.add _ _ (aux_decl_224 K S) hN.1 (of_finset_lem_265 hT) fun V hV => by
    rw [aux_lem_32305, hST V hV, aux_eq_lem_4440, div_mul_cancel₀ _ (aux_ne_zero_lem_924 _ _)]
  have aux_sym_6589 := (Inter.AuxNs860.aux_sym_256 hm).le hm ⟨a1, rfl⟩ fun b => by
    rcases eq_or_ne (aux_sym_2135 (fun s : ({1, u} : Finset F) => (s : F)) 1 b.1 (u - aux_sym_2745 Ω c)) 0 with h | h
    · rw [h, aux_sym_3619]
    · exact aux_sym_1385 ▸ aux_sym_6850 (pos_iff_ne_zero.2 h)
        (csInf_le (OrderBot.bddBelow _) (e ▸ AuxNs112.aux_lem_523 b (finset_lem_56 u).aux_sym_82 w))
  have d3 : (0 : ℝ) ≤ (aux_sym_3308 Ω S).aux_sym_377 - (aux_sym_3308 Ω T).aux_sym_377 := by
    have := hN.2
    rw [hL.deg N hN.1] at this
    rw [← (hL.cl S hS).1, d1, (hL.cl T hT).1, AuxNs84.aux_lem_25787]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (aux_sym_2928 Ω F)]
  have aux_sym_5663 : ∀ P, aux_decl_372 L (fun s : S => (s : F)) t P =
      aux_decl_372 L (fun s : T => (s : F)) t P - aux_sym_181 fun b => aux_sym_6360 (l N P b) := fun P => by
    have z := hL.size _ hN.1 P
    have z' := hL.size _ (of_finset_lem_265 hT) P
    simp only [aux_decl_372, ← (hL.cl S hS).2, ← (hL.cl T hT).2, d2]
    rw [← neg_add', add_comm, ← hm.fld_1035.add _ _ z.2 z'.2]
    exact congrArg (fun φ => -aux_sym_181 φ) (funext fun b => aux_lem_10854 (z.aux_sym_233 b).ne' (z'.aux_sym_233 b).ne')
  simp only [aux_sym_5663, Finset.sum_sub_distrib] at a2
  have := mul_nonneg aux_sym_6589 d3
  rw [aux_sym_9993.aux_decl_262 hB hST.aux_sym_378 aux_sym_9993.rfl, aux_decl_262, map_sub, LinearMap.sub_apply, mul_sub, aux_decl_224, aux_decl_224, aux_decl_224, a2, a3]
  unfold aux_sym_6081 aux_sym_3308 at *
  linarith

end aux_sym_5167.AuxNs6225.AuxNs4727
