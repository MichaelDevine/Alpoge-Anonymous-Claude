import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank26
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem aux_nonempty_lem_29 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hC : AuxNs2638) (hA : ValuationNormNnrealStruct)
    (ht : AuxNs311 L t) : Nonempty (aux_sym_3292 L t) := by
  obtain ⟨_, π, hπ, -⟩ := (hA.mean L Ω t ht).aux_sym_7738 AuxNs345.aux_decl_417
  obtain ⟨P⟩ := (hC.fld_2430 L (AuxNs345.aux_decl_417 (L := L) (t := t)).1).nonempty
  exact ⟨(hπ P).choose⟩

theorem aux_sym_385 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hA : ValuationNormNnrealStruct) (ht : AuxNs311 L t)
    (T : Finset Ω) : ∃ θ : aux_sym_3292 L t → ℝ≥0, (∀ b, 1 ≤ θ b) ∧ AuxNs46 (fun b => aux_sym_6360 (θ b)) ∧ ∀ b, ∀ a ∈ T, b.1 a ≤ θ b := by
  have hM := hA.mean L Ω t ht
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => le_rfl, by simp only [aux_sym_1385]; exact aux_lem_23833, by simp⟩
  | insert a T _ ih =>
    obtain ⟨θ, h1, h2, h3⟩ := ih
    by_cases ha : a = 0
    · exact ⟨θ, h1, h2, by simpa [ha] using h3⟩
    refine ⟨fun b => max (θ b) (b.1 a), fun b => le_max_of_le_left (h1 b), ?_, fun b c hc => ?_⟩
    · convert hM.map₂ min _ _ (by simp) h2 (hM.product a ha).1 using 2 with b
      have p1 : 0 < θ b := one_pos.trans_le (h1 b)
      have p2 : 0 < b.1 a := zero_lt_iff.mpr (by simpa using ha)
      beta_reduce
      rcases le_total (θ b) (b.1 a) with h | h
      · rw [max_eq_right h, min_eq_right (aux_sym_6850 p1 h)]
      · rw [max_eq_left h, min_eq_left (aux_sym_6850 p2 h)]
    · rcases Finset.mem_insert.mp hc with rfl | hc
      · exact le_max_right _ _
      · exact le_max_of_le_left (h3 b c hc)

theorem aux_lem_16350 : auxDef_12452 := by
  intro ⟨hC, hA⟩ h_step_37608 h_step_54047 h_step_22483 h_step_9985 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy E l hL S₀ S a Z hW h_step_26491
  have := hx.closed
  have hD := h_step_9985 L Ω K t x ht hx B hB F y hy E l hL
  obtain ⟨hS, hmul, -⟩ := h_step_22483 Ω F
  obtain ⟨n0, n1, aux_sym_2720, hpos, hw⟩ := hW
  obtain ⟨h_step_6852, u1, -, aux_sym_10939, -⟩ := h_step_54047 Ω F (aux_sym_3308 Ω S₀) Z
  have u4 := aux_sym_10939 (by rw [h_step_26491.card hC]; exact hw)
  have hex : ∀ P : Z, ∃ c : F → Ω, h_step_6852 (∑ s ∈ S₀, c s • s) = Pi.single P 1 := fun P => by
    obtain ⟨e, he, h⟩ : Pi.single P 1 ∈ (aux_sym_2217 Ω (aux_sym_3308 Ω S₀)).map h_step_6852 := by rw [u4]; trivial
    rw [← aux_sym_2720] at he
    obtain ⟨c, -, rfl⟩ := Submodule.mem_span_finset.mp he
    exact ⟨c, h⟩
  choose c hc using hex
  obtain ⟨θ, t1, t2, aux_sym_9222⟩ := aux_sym_385 hA ht (Finset.univ.biUnion fun P : Z => S₀.image (c P))
  refine ⟨-(Z.card * aux_sym_181 fun b => aux_sym_6360 (θ b)), fun R N N' nR hP s1 s2 ν ν' U U' hI hr hI' hm hH => ?_⟩
  have e1 := (hL.add _ _ _ hP.1 (of_finset_lem_265 n1) s1).1
  have e2 := (hL.add _ _ _ (of_finset_lem_265 n0) (of_finset_lem_265 nR) s2).1
  rw [(hL.cl S n1).1] at e1
  rw [(hL.cl S₀ n0).1, (hL.cl R nR).1] at e2
  have h_step_13052 := (hP.1.add (of_finset_lem_265 n1)).congr s1
  have hP' : AuxNs11 L t y B N' := ⟨h_step_13052, hP.2.trans (by
    rw [hL.deg _ h_step_13052, hL.deg _ hP.1, e1, AuxNs84.aux_lem_25787]; exact_mod_cast by omega)⟩
  have := hC.fld_1753 Ω F (E N)
  have aux_sym_1384 : U = aux_sym_2217 Ω (E N) :=
    Submodule.eq_of_le_of_finrank_eq ((hD _ hP).2 ν U hI).1 (by exact_mod_cast hr.trans (hD _ hP).1.symm)
  have h_step_731 := ((hD _ hP').2 ν' U' hI').1
  obtain ⟨ev, aux_sym_3055, aux_sym_2416, -, -⟩ := h_step_54047 Ω F (E N') Z
  have aux_sym_10836 : ∀ P : Z, AuxNs32 (l (aux_decl_224 K R) P) := fun P => hL.size _ (of_finset_lem_265 nR) P
  have key : ∀ (b : aux_sym_3292 L t) (z : Z → Ω), ∃ φ ∈ U', ev φ = z ∧ ν' b φ ≤ θ b * aux_decl_431 (fun P : Z => l (aux_decl_224 K R) P) b z := by
    intro b z
    have hr : ∀ P : Z, ∃ r ∈ R, b.1 (P.1.val (r * P.1.aux_sym_350 ^ aux_sym_3308 Ω R P)) = l (aux_decl_224 K R) P b := fun P => by
      obtain ⟨r, -, h⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset R) ⟨⟨_, nR.choose_spec.1⟩, Finset.mem_univ _⟩
        fun i => b.1 (P.1.val (i / P.1.aux_sym_350 ^ low (fun s : R => (s : F)) P.1))
      exact ⟨r, r.2, by rw [(hL.cl R nR).2, aux_decl_367, h, ((hS R nR).2.2 P).1, zpow_neg, div_eq_mul_inv]⟩
    choose r r1 r2 using hr
    have aux_sym_1252 : ∀ P : Z, P.1.val (r P * P.1.aux_sym_350 ^ aux_sym_3308 Ω R P) ≠ 0 := fun P h => by
      have := (aux_sym_10836 P).aux_sym_233 b
      rw [← r2, h, map_zero] at this
      exact lt_irrefl _ this
    have aux_sym_5846 := hI'.1.1 b
    have m : ∀ P : Z, (∑ s ∈ S₀, c P s • s) * r P ∈ U' ∧ ν' b ((∑ s ∈ S₀, c P s • s) * r P) ≤ θ b := fun P => by
      have q : ∀ s ∈ S₀, c P s • s * r P ∈ U' ∧ ν' b (c P s • s * r P) ≤ θ b := fun s hs => by
        obtain ⟨aux_sym_1323, aux_sym_1492⟩ := hH _ (Finset.mem_coe.mpr (Finset.mul_mem_mul hs (r1 P)))
        rw [smul_mul_assoc, aux_eq_lem_10001 aux_sym_5846 _ aux_sym_1323]
        exact ⟨U'.smul_mem _ aux_sym_1323, (mul_le_of_le_one_right' (aux_sym_1492 b)).trans (aux_sym_9222 b _ (Finset.mem_biUnion.mpr
          ⟨P, Finset.mem_univ _, Finset.mem_image_of_mem _ hs⟩))⟩
      rw [Finset.sum_mul]
      exact ⟨sum_mem fun s hs => (q s hs).1, sum_le_of_nnreal_finset_lem_2 aux_sym_5846 _ q⟩
    refine ⟨∑ P : Z, (z P / P.1.val (r P * P.1.aux_sym_350 ^ aux_sym_3308 Ω R P)) • ((∑ s ∈ S₀, c P s • s) * r P),
      sum_mem fun P _ => U'.smul_mem _ (m P).1, ?_, sum_le_of_nnreal_finset_lem_2 aux_sym_5846 _ fun P _ => ⟨U'.smul_mem _ (m P).1, ?_⟩⟩
    · ext Q
      have q : ∀ P : Z, ev ((∑ s ∈ S₀, c P s • s) * r P) Q =
          (Pi.single P 1 : Z → Ω) Q * Q.1.val (r P * Q.1.aux_sym_350 ^ aux_sym_3308 Ω R Q) := fun P => by
        have m0 : ∑ s ∈ S₀, c P s • s ∈ aux_sym_2217 Ω (aux_sym_3308 Ω S₀) := sum_mem fun s hs => Submodule.smul_mem _ _ ((hS S₀ n0).1 s hs)
        rw [aux_sym_3055 _ (h_step_731 (m P).1), e2, aux_eq_lem_3953 hC m0 ((hS R nR).1 _ (r1 P)), ← u1 _ m0, hc]
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single Q]
      · rw [map_smul, Pi.smul_apply, q, Pi.single_eq_same, one_mul, smul_eq_mul, div_mul_cancel₀ _ (aux_sym_1252 Q)]
      · intro P _ h
        rw [map_smul, Pi.smul_apply, q, Pi.single_eq_of_ne' h, zero_mul, smul_zero]
      · simp
    · rw [aux_eq_lem_10001 aux_sym_5846 _ (m P).1, map_div₀, r2, mul_comm]
      exact mul_le_mul' (m P).2 (Finset.le_sup (f := fun P : Z => b.1 (z P) / l (aux_decl_224 K R) P b) (Finset.mem_univ P))
  obtain ⟨b₀⟩ := aux_nonempty_lem_29 hC hA ht
  have aux_sym_1139 : U'.map ev = ⊤ := eq_top_iff.mpr fun z _ => let ⟨φ, h, e, _⟩ := key b₀ z; ⟨φ, h, e⟩
  have aux_sym_6527 : aux_sym_2217 Ω (E N') ⊓ LinearMap.ker ev = U.map (LinearMap.mulLeft Ω a) := by
    have : E N' - ∑ P ∈ Z, Finsupp.single P 1 = E N - aux_decl_448 Ω a := by rw [e1, ← h_step_26491.2.2]; abel
    rw [aux_sym_2416, this, aux_sym_1384]
    ext φ
    refine ⟨fun h => ⟨a⁻¹ * φ, (hmul a _ h_step_26491.1 _).mp ?_, mul_inv_cancel_left₀ h_step_26491.1 φ⟩, ?_⟩
    · rwa [mul_inv_cancel_left₀ h_step_26491.1]
    · rintro ⟨ψ, h, rfl⟩
      exact (hmul a _ h_step_26491.1 _).mpr h
  have h_step_8063 : U' = aux_sym_2217 Ω (E N') := le_antisymm h_step_731 fun ψ hψ => by
    obtain ⟨φ, h, e, -⟩ := key b₀ (ev ψ)
    have : ψ - φ ∈ aux_sym_2217 Ω (E N') ⊓ LinearMap.ker ev := ⟨sub_mem hψ (h_step_731 h), by simp [e]⟩
    rw [aux_sym_6527] at this
    obtain ⟨χ, h1, h2⟩ := this
    have := add_mem (hm χ h1).1 h
    rwa [show a * χ = ψ - φ from h2, sub_add_cancel] at this
  refine ⟨by rw [h_step_8063]; exact (hD _ hP').1, ?_⟩
  rw [← h_step_8063] at aux_sym_6527
  obtain ⟨aux_sym_1323, aux_sym_1492⟩ := (hA.degree L Ω t ht F (Z → Ω) F).aux_sym_8109 ν' ev U' hI'.1
  obtain ⟨g1, g2⟩ := h_step_37608 L Ω t ht Z _ aux_sym_10836
  rw [aux_sym_1139] at aux_sym_1323 aux_sym_1492
  have aux_sym_5336 := (hA.degree L Ω t ht (Z → Ω) (Z → Ω) F).map_le _ (fun b => aux_decl_310 (ν' b) ev U') LinearMap.id ⊤ θ g1
    (by rw [Submodule.map_id]; exact aux_sym_1323) (fun b => one_pos.trans_le (t1 b)) t2 fun b z _ => by
      obtain ⟨φ, h, rfl, e⟩ := key b z
      exact (aux_le_lem_3150 ev h).trans e
  rw [LinearMap.ker_id, inf_bot_eq, submodule_eq_zero_of_nnreal_lem hA ht, Submodule.map_id, aux_sym_1492, g2, aux_sym_6527, finrank_top, finrank_fintype_fun_eq_card,
    Fintype.card_coe, Finset.sum_coe_sort Z fun P => aux_sym_181 fun b => aux_sym_6360 (l (aux_decl_224 K R) P b)] at aux_sym_5336
  have aux_sym_5555 := le_of_submodule_linear_map_lem_4 hA ht (ν' := ν') (LinearMap.mulLeft Ω a) hI.1 (of_submodule_nnreal_lem hA ht hI'.1 (aux_sym_6527 ▸ inf_le_left))
    (fun b v aux_sym_6589 => (hm v aux_sym_6589).2 b) fun v _ h => (mul_eq_zero.mp h).resolve_left h_step_26491.1
  linarith

end aux_sym_5167.AuxNs6225.AuxNs4727
