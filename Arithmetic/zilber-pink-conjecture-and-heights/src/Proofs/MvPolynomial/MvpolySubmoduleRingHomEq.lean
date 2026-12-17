import Mathlib
import Proofs.Scheme.SchemeIntermediateFieldMvpoly
set_option autoImplicit false

noncomputable section

namespace aux_sym_9078.F

open MvPolynomial

private theorem eval_eq_lem_43 {κ : Type} [Fintype κ] {P : MvPolynomial κ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i, d i = k := by
    rw [← hP (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.sum_fintype] <;> simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    aux_sym_8921]
  ring

private theorem aux_lem_7253 {κ : Type} {x y : κ → ℂ} (h : aux_sym_5591 x y) : aux_sym_5591 y x := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s⁻¹, inv_ne_zero hs, by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]⟩

private theorem aux_lem_29024 {κ : Type} {x y z : κ → ℂ} (h : aux_sym_5591 x y) (h' : aux_sym_5591 y z) : aux_sym_5591 x z := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  exact ⟨t * s, mul_ne_zero ht hs, by rw [smul_smul]⟩

private theorem iff_of_complex_lem_85 {A κ : Type} [Fintype κ] {θ : A → κ → ℂ} {K : Set ℂ}
    {f : A → ℂ} (hf : f ∈ mvpolyComplexCoeffDef_14 θ K) {a b : A} (h : aux_sym_5591 (θ a) (θ b)) : f a = 0 ↔ f b = 0 := by
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, hs, hab⟩ := h
  show eval (θ a) P = 0 ↔ eval (θ b) P = 0
  rw [hab, eval_eq_lem_43 hP]
  simp [hs]

private theorem iff_of_complex_lem_36 {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
    {K : Set ℂ} {V : Set A} (hV : aux_sym_223 X (mvpolyComplexCoeffDef_14 θ K) V) {a b : A} (ha : a ∈ X) (hb : b ∈ X)
    (h : aux_sym_5591 (θ a) (θ b)) : a ∈ V ↔ b ∈ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact and_congr (iff_of_true ha hb) (forall₂_congr fun f hf => iff_of_complex_lem_85 (hT hf) h)

private theorem eval_iff_of_mvpoly_ring_hom_lem {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
    {σ : ℂ ≃+* ℂ} {p p' : A} (h : AuxNs39 X θ σ p p') {P : MvPolynomial κ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) : eval (θ p') (map σ.toRingHom P) = 0 ↔ eval (θ p) P = 0 := by
  obtain ⟨-, -, s, hs, hθ⟩ := h
  have hσ : eval (fun i => σ (θ p i)) (map σ.toRingHom P) = σ (eval (θ p) P) :=
    (map_eval σ.toRingHom (θ p) P).symm
  rw [hθ, eval_eq_lem_43 (hP.map _), hσ]
  simp [hs]

private theorem aux_eq_lem_15723 (σ : ℂ ≃+* ℂ) {κ : Type} (P : MvPolynomial κ ℂ) :
    map σ.toRingHom (map σ.symm.toRingHom P) = P := by
  ext m
  simp [coeff_map]

private theorem of_ring_hom_complex_lem_47 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {σ : ℂ ≃+* ℂ}
    {a b : A} (h : AuxNs39 X θ σ.symm a b) : AuxNs39 X θ σ b a := by
  obtain ⟨ha, hb, s, hs, hθ⟩ := h
  have h_step_34880 : σ s ≠ 0 := (map_ne_zero σ).mpr hs
  refine ⟨hb, ha, (σ s)⁻¹, inv_ne_zero h_step_34880, ?_⟩
  funext i
  have hi := congrFun hθ i
  simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
  rw [hi, map_mul, RingEquiv.apply_symm_apply, inv_mul_cancel_left₀ h_step_34880]

private theorem iff_of_ring_hom_complex_lem_3 {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
    {σ : ℂ ≃+* ℂ} {K : Set ℂ} (hK : ∀ y ∈ K, σ y = y) {f : A → ℂ} (hf : f ∈ mvpolyComplexCoeffDef_14 θ K)
    {p p' : A} (h : AuxNs39 X θ σ p p') : f p = 0 ↔ f p' = 0 := by
  obtain ⟨k, P, hP, hc, rfl⟩ := hf
  have aux_sym_5060 : map σ.toRingHom P = P := by
    ext m
    simp [coeff_map, hK _ (hc m)]
  have key := eval_iff_of_mvpoly_ring_hom_lem h hP
  rw [aux_sym_5060] at key
  exact key.symm

private theorem complex_subset_of_subfield_lem (K : Subfield ℂ) (hK : IsAlgClosed K) :
    (aux_sym_4014 : Set ℂ) ⊆ K := by
  intro x hx
  have hxQ : IsIntegral ℚ x := mem_algebraicClosure_iff'.mp hx
  have hxK : IsIntegral K x := hxQ.tower_top
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one K x
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hxK))
  rw [← hy]
  exact y.2

private theorem complex_lem_57 : (aux_sym_4014 : Set ℂ).Countable :=
  (Algebraic.countable ℚ ℂ).mono fun _ hx => mem_algebraicClosure_iff.mp hx

private theorem subset_of_complex_lem_7 {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {W : Set A}
    (hW : aux_sym_223 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun _ h => h.1

private theorem of_complex_lem_543 {A κ : Type} {θ : A → κ → ℂ} {K K' : Set ℂ} (h_step_48209 : K ⊆ K') {W : Set A}
    (hW : mvpolyComplexCoeffDef_7 θ K W) : mvpolyComplexCoeffDef_7 θ K' W := fun k P hP h_step_42658 =>
  Submodule.span_mono (fun Q hQ => show Q.IsHomogeneous k ∧ (∀ m, Q.coeff m ∈ K') ∧ ∀ τ ∈ W, eval (θ τ) Q = 0 from
    ⟨hQ.1, fun m => h_step_48209 (hQ.2.1 m), hQ.2.2⟩) (hW k P hP h_step_42658)

end aux_sym_9078.F

open MvPolynomial

theorem aux_sym_9078.F.aux_decl_891 : aux_sym_9078.F.aux_sym_10678 → aux_sym_9078.F.aux_sym_10769 → aux_sym_9078.F.aux_sym_8323 → aux_sym_9078.F.aux_sym_5953 → aux_sym_9078.F.aux_sym_3199 → aux_sym_9078.F.aux_sym_7320 := by
  intro hN1 hTR h_step_11496 h_step_2971 hP2 A κ _ X θ 𝒯 aux_sym_1043 sp AuxStruct232 ζ hM hS
  have aux_sym_6367 : ∀ W W', W ⊆ W' → dim X (aux_sym_4243 θ) W ≤ dim X (aux_sym_4243 θ) W' :=
    (hN1 A X (aux_sym_4243 θ) (h_step_11496 A κ X θ 𝒯 hM).1).2.2.2.1
  have h_step_2444 : ∀ K : Set ℂ, (aux_sym_4014 : Set ℂ) ⊆ K → ∀ p ∈ X, aux_decl_367 X θ K p ⊆ sp p := by
    intro K hK p hp τ hτ
    have aux_sym_2720 := (hS.least p hp).1
    obtain ⟨hsub, h_step_45035⟩ := hS.sub _ aux_sym_2720.1
    obtain ⟨T, hT, h_step_54640⟩ := ((h_step_2971 A κ X θ).1 _ hsub.1).2.1 K (aux_sym_9078.F.of_complex_lem_543 hK h_step_45035)
    have hp' := aux_sym_2720.2
    rw [h_step_54640] at hp' ⊢
    exact ⟨hτ.1, fun f hf => hτ.2 f (hT hf) (hp'.2 f hf)⟩
  refine ⟨⟨fun S hS' => (hS.sub S hS').1, fun W hW => ?_⟩, fun K hK p hp => ?_, fun σ hσ => ?_⟩
  · obtain ⟨p, hpW, hWl⟩ := (hP2 A κ X θ 𝒯 hM).1 W aux_sym_4014 hW aux_sym_9078.F.complex_lem_57
    have hpX : p ∈ X := aux_sym_9078.F.subset_of_complex_lem_7 hW.1 hpW
    exact ⟨sp p, ⟨(hS.least p hpX).1.1, hWl.trans (h_step_2444 _ subset_rfl p hpX)⟩,
      fun S hS' => (hS.least p hpX).2 ⟨hS'.1, hS'.2 hpW⟩⟩
  · have hloc := h_step_2444 K (aux_sym_9078.F.complex_subset_of_subfield_lem K hK) p hp
    refine ⟨hloc, fun W hpW hW => ?_⟩
    have hsub := hW.trans hloc
    have hinf : sInf {n | ∃ S, aux_sym_1043 S ∧ W ⊆ S ∧ dim X (aux_sym_4243 θ) S = n} = dim X (aux_sym_4243 θ) (sp p) := by
      refine le_antisymm (Nat.sInf_le ⟨sp p, (hS.least p hp).1.1, hsub, rfl⟩)
        (le_csInf ⟨_, sp p, (hS.least p hp).1.1, hsub, rfl⟩ ?_)
      rintro n ⟨S, hS', h_step_18403, rfl⟩
      exact aux_sym_6367 _ _ ((hS.least p hp).2 ⟨hS', h_step_18403 hpW⟩)
    simp only [aux_sym_3781, hinf]
  · have hσ' : σ.symm ζ = ζ := σ.symm_apply_eq.mpr hσ.symm
    have h_step_33658 : AuxNs504 X (aux_sym_4243 θ) (AuxNs39 X θ σ) := by
      refine ⟨fun τ τ' h => ⟨h.1, h.2.1⟩, fun τ hτ => ?_, fun τ' hτ' => ?_, ?_, ?_⟩
      · obtain ⟨τ', h, -⟩ := hS.aux_sym_7594 σ hσ τ hτ
        exact ⟨τ', h⟩
      · obtain ⟨τ, h, -⟩ := hS.aux_sym_7594 σ.symm hσ' τ' hτ'
        exact ⟨τ, aux_sym_9078.F.of_ring_hom_complex_lem_47 h⟩
      · rintro f ⟨k, P, hP, -, rfl⟩
        exact ⟨fun τ => eval (θ τ) (map σ.toRingHom P), ⟨k, _, hP.map _, fun _ => Set.mem_univ _, rfl⟩,
          fun τ τ' h => (aux_sym_9078.F.eval_iff_of_mvpoly_ring_hom_lem h hP).symm⟩
      · rintro f ⟨k, P, hP, -, rfl⟩
        refine ⟨fun τ => eval (θ τ) (map σ.symm.toRingHom P),
          ⟨k, _, hP.map _, fun _ => Set.mem_univ _, rfl⟩, fun τ τ' h => ?_⟩
        have key := aux_sym_9078.F.eval_iff_of_mvpoly_ring_hom_lem h (hP.map σ.symm.toRingHom)
        rw [aux_sym_9078.F.aux_eq_lem_15723] at key
        exact key.symm
    have h_step_53427 : ∀ a b, a ∈ X → b ∈ X → aux_sym_5591 (θ a) (θ b) → sp a ⊆ sp b := by
      intro a b ha hb h
      have hb' := (hS.least b hb).1
      have ha' : a ∈ sp b :=
        (aux_sym_9078.F.iff_of_complex_lem_36 (hS.sub _ hb'.1).1.1 ha hb h).2 hb'.2
      exact (hS.least a ha).2 ⟨hb'.1, ha'⟩
    have h_step_11420 : ∀ p p', AuxNs39 X θ σ p p' → dim X (aux_sym_4243 θ) (sp p') = dim X (aux_sym_4243 θ) (sp p) := by
      intro p p' h
      obtain ⟨p'', h'', hd⟩ := hS.aux_sym_7594 σ hσ p h.1
      have aux_sym_5649 : aux_sym_5591 (θ p'') (θ p') := aux_sym_9078.F.aux_lem_29024 (aux_sym_9078.F.aux_lem_7253 h''.2.2) h.2.2
      have heq : sp p'' = sp p' := (h_step_53427 _ _ h''.2.1 h.2.1 aux_sym_5649).antisymm
        (h_step_53427 _ _ h.2.1 h''.2.1 (aux_sym_9078.F.aux_lem_7253 aux_sym_5649))
      rw [← heq, hd]
    refine ⟨h_step_33658, fun p p' h => ⟨h_step_11420 p p' h, fun K hK => ?_⟩⟩
    have mem_iff : ∀ V, aux_sym_223 X (mvpolyComplexCoeffDef_14 θ K) V → ∀ a b, AuxNs39 X θ σ a b → (a ∈ V ↔ b ∈ V) := by
      rintro V ⟨T, hT, rfl⟩ a b hab
      exact and_congr (iff_of_true hab.1 hab.2.1)
        (forall₂_congr fun f hf => aux_sym_9078.F.iff_of_ring_hom_complex_lem_3 hK (hT hf) hab)
    refine ⟨Set.ext fun τ => and_congr_right fun _ => forall₂_congr fun f hf =>
      imp_congr_left (aux_sym_9078.F.iff_of_ring_hom_complex_lem_3 hK hf h).symm, fun V hV => ⟨mem_iff V hV p p' h, ?_⟩⟩
    rintro ⟨W, hW, h_step_145, hWV, hdim, aux_sym_2720⟩
    have h_step_39582 := (hTR A X (aux_sym_4243 θ) _ h_step_33658).1
    obtain ⟨-, hmem, -, h_step_46390, h_step_26287⟩ := (hTR A X (aux_sym_4243 θ) _ h_step_39582).2 W hW.1
    have h_step_2336 : dim X (aux_sym_4243 θ) (aux_sym_4418 (flip (AuxNs39 X θ σ)) W) = dim X (aux_sym_4243 θ) W := by
      simp only [dim, h_step_26287]
    refine ⟨aux_sym_4418 (flip (AuxNs39 X θ σ)) W, h_step_46390 hW, (hmem p' p h).mp h_step_145, ?_, h_step_2336.symm ▸ hdim, ?_⟩
    · rintro τ ⟨y, hy, hR⟩
      exact (mem_iff V hV τ y hR).mpr (hWV hy)
    · rintro τ ⟨y, hy, hR⟩
      rw [h_step_2336, ← h_step_11420 τ y hR, ← h_step_11420 p p' h]
      exact aux_sym_2720 y hy
