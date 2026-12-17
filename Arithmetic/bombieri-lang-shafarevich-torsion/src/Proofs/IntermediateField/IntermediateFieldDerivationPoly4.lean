import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule
import Proofs.IntermediateField.IntermediateFieldValuationPolyMem

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs1946
open IntermediateField GT aux_sym_10583 AuxNs5267.aux_sym_2504.J Set
open AuxNs5946 (aux_sym_7787)
section
variable {k Ω R L B Λ S I I' : Type} [Field k] [Field Ω] [Field R] [Field L] [Field B] [Algebra Ω R] [Algebra Ω L] [Algebra Ω B] {r : ℕ} (ψ : Fin r → R)
theorem of_alg_hom_lem_101 [Fintype I] [Fintype I'] {ι : I → R →ₐ[Ω] L} (h : AuxNs216 ι) (e : I' ≃ I) : AuxNs216 (ι ∘ e) :=
  ⟨(e.iSup_comp (g := fun i => (ι i).fieldRange)).trans h.1, by rw [Fintype.card_congr e]; exact h.2⟩
variable [Fintype Λ]
theorem prod_eq_of_alg_hom_lem_3 [Fintype S] (ι : (Λ × S) × Fin r → R →ₐ[Ω] L) : aux_sym_1028 ψ ι = ∏ l, aux_sym_1028 ψ (ι ∘ aux_sym_246 l) := Fintype.prod_prod_type _
theorem prod_eq_of_alg_hom_lem [Fintype S] (ι : (Λ × S) × Fin r → R →ₐ[Ω] L) (π : Λ → Equiv.Perm (S × Fin r)) : aux_sym_1028 ψ (ι ∘ aux_decl_29 π) = ∏ l, aux_sym_1028 ψ ((ι ∘ aux_sym_246 l) ∘ π l) :=
  (prod_eq_of_alg_hom_lem_3 ψ _).trans (Finset.prod_congr rfl fun l _ => congrArg (aux_sym_1028 ψ) (aux_eq_lem_7097 π ι l))
theorem aux_lem_32949 (F : Type) [Field F] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] (ι : Λ × Fin r → R →ₐ[Ω] L) : ∀ x ∈ Φ k ψ ι, x ∈ Φ F ψ ι :=
  show Φ k ψ ι ≤ (Φ F ψ ι).restrictScalars k from adjoin_le_iff.2 (subset_adjoin F _)
variable [Algebra k B] [Algebra k L] (α : B →ₐ[k] L) {j : Λ × Fin r → R →ₐ[Ω] B} {j' : Λ × Fin r → R →ₐ[Ω] L}
theorem aux_lem_20762 (h : ∀ i a, α (j i a) = j' i a) : α (aux_sym_1028 ψ j) = aux_sym_1028 ψ j' :=
  aux_decl_361 (α : B →+* L) (fun l a b => j (l, a) (ψ b)) (fun l a b => j' (l, a) (ψ b)) fun l a b => h (l, a) (ψ b)
theorem aux_eq_lem_16259 (h : ∀ i a, α (j i a) = j' i a) (π : Equiv.Perm (Λ × Fin r)) : α (aux_sym_1028 ψ (j ∘ π) / aux_sym_1028 ψ j) = aux_sym_1028 ψ (j' ∘ π) / aux_sym_1028 ψ j' := by
  rw [map_div₀, aux_lem_20762 ψ α h, aux_lem_20762 ψ α (j := j ∘ π) (j' := j' ∘ π) fun i => h (π i)]
theorem aux_lem_18244 (h : ∀ i a, α (j i a) = j' i a) : ∀ x ∈ Φ k ψ j, α x ∈ Φ k ψ j' :=
  show Φ k ψ j ≤ (Φ k ψ j').comap α from adjoin_le_iff.2 (range_subset_iff.2 fun π =>
    show α (aux_sym_1028 ψ (j ∘ π) / aux_sym_1028 ψ j) ∈ Φ k ψ j' from subset_adjoin _ _ ⟨π, (aux_eq_lem_16259 ψ α h π).symm⟩)
end

theorem aux_sym_1573 {F L B σ Λ P Q T : Type} [Field F] [Field L] [Field B] [Algebra F L] [Algebra F B] [Fintype σ] [DecidableEq σ] [Fintype Λ] [Fintype Q] [Fintype T]
    {D : σ → Derivation F L L} {O : ValuationSubring L} (o : Over F O) {m c C : ℕ} (α : Λ ⊕ Fin (c * C + c) → B →ₐ[F] L) (ρ : P → B) (x : Q → L) (w₀ : T → B)
    (w : Λ ⊕ Fin (c * C + c) → T → L) (aux_sym_8790 : ∀ l a, w l a = α l (w₀ a)) {f : B} (hf : f ∈ Submodule.span F (range ρ) ^ C) (hw : ∀ a, f * w₀ a ∈ Submodule.span F (range ρ) ^ C)
    {G : L} {h : O.ValueGroup} (g1 : aux_sym_6738 D O m G (h ^ c)) (g2 : ∀ q, aux_sym_6738 D O m (G * x q) (h ^ c)) (aux_sym_8244 : ∀ π : _ → P, aux_sym_6738 D O m (G * ∏ l, α l (ρ (π l))) (h ^ c))
    (hb : ∀ l, h ≤ ht (w l) O) : aux_sym_6738 D O (C * m + m) (G ^ C * (∏ l, α l f) * G) (ht x O * ∏ l, ht (w (.inl l)) O)⁻¹ := by
  obtain ⟨u, hu, u0, aux_sym_538⟩ := aux_ne_zero_lem_662 x O
  choose v aux_sym_6589 v0 ev using fun l => aux_ne_zero_lem_662 (w l) O
  have h1 : aux_sym_6738 D O m (G * u) (h ^ c) := by
    rcases hu with e | ⟨π, e⟩
    · rw [e, mul_one]; exact g1
    · rw [← e]; exact g2 π
  have h2 : ∀ l, ∃ f' ∈ Submodule.span F (range ρ) ^ C, α l f' = α l f * v l := fun l => by
    rcases aux_sym_6589 l with e | ⟨a, e⟩
    · exact ⟨f, hf, by rw [e, mul_one]⟩
    · exact ⟨_, hw a, by rw [map_mul, ← e, aux_sym_8790]⟩
  choose f' hf' aux_sym_2110 using h2
  have h3 : aux_sym_6738 D O (C * m) (G ^ C * ∏ l, α l (f' l)) ((h ^ c) ^ C) := aux_le_lem_6545 (o := o) le_rfl C (aux_sym_7739 α ρ G (submoduleDef_60 D m (h ^ c) F o) aux_sym_8244 C f' hf')
  have h4 := (h3.mul h1).smul (g' := (u * ∏ l, v l)⁻¹) (γ' := (ht x O * ∏ l, ht (w (.inl l)) O)⁻¹) (by
    rw [map_inv₀, map_mul, map_prod, aux_sym_538, Finset.prod_congr rfl fun l _ => ev l, Fintype.prod_sum_type, ← pow_mul, ← pow_add]
    refine aux_lem_474 ?_ (Finset.prod_ne_zero_iff.2 fun l _ => (aux_lt_lem_574 _ _).ne')
    have := Finset.pow_card_le_prod Finset.univ (fun l => ht (w (.inr l)) O) _ fun l _ => hb (.inr l)
    rwa [Finset.card_univ, Fintype.card_fin] at this)
  rwa [Finset.prod_congr rfl fun l _ => aux_sym_2110 l, prod_eq_lem_113 _ _ _ u0 v0] at h4

section
variable {F Ω R B L Λ : Type} [Field F] [CharZero F] [Field Ω] [Field R] [Field B] [Field L] [Algebra F Ω] [Algebra Ω R] [Algebra F R] [IsScalarTower F Ω R]
  [Algebra Ω B] [Algebra F B] [IsScalarTower F Ω B] [Algebra Ω L] [Algebra F L] [IsScalarTower F Ω L] [Fintype Λ] {r s : ℕ} {ψ : Fin r → R}
theorem gen (hC : auxDef_3520) (aux_sym_10732 : AuxNs15 Ω R) (ge : AuxNs360 Ω R) (bi : auxDef_6619 Ω ψ) (hs : 4 ≤ s) {ι : (Λ × Fin s) × Fin r → R →ₐ[Ω] L} (h_step_20337 : AuxNs216 ι) (l : Λ)
    (E₀ : IntermediateField (Φ F ψ ι) L) (h : ∀ i a, ι (aux_sym_246 l i) a ∈ E₀) : E₀ = ⊤ := by
  obtain ⟨-, -, cr⟩ := hC F Ω R aux_sym_10732 ge r ψ bi _ L ι h_step_20337
  obtain ⟨e⟩ := aux_sym_240 (s := s) (by omega) bi.1
  obtain ⟨E, hE⟩ : ∃ E : IntermediateField Ω L, ∀ x, x ∈ E ↔ x ∈ E₀ := ⟨E₀.toSubfield.toIntermediateField fun a => by
    rw [← (ι (aux_sym_246 l (e none))).commutes a]; exact h _ _, fun _ => Iff.rfl⟩
  have cd : 4 ≤ Fintype.card (Λ × Fin s) := hs.trans ((Fintype.card_fin s).ge.trans (Fintype.card_le_of_injective (Prod.mk l) (Prod.mk_right_injective l)))
  obtain ⟨A, -, hA, hz⟩ := cr cd (e.trans (aux_sym_246 l))
  have h1 : ⨆ i, (ι ((e.trans (aux_sym_246 l)) i)).fieldRange ≤ E := iSup_le fun i => by
    rintro _ ⟨a, rfl⟩
    exact (hE _).2 (h (e i) a)
  have h2 : ⊤ ≤ E := h_step_20337.1.ge.trans (iSup_le fun p => by
    obtain ⟨c', ν, hν, h⟩ := hz p
    exact aux_sym_283 bi.2.2 E (ι p) A (fun a b => h1 (hA a b)) c' ν (fun a => (hE _).2 (E₀.algebraMap_mem ⟨ν a, hν a⟩)) h)
  exact eq_top_iff.2 fun x _ => (hE x).1 (h2 trivial)

theorem aux_lem_221 (hP : auxDef_12860) (hC : auxDef_3520) (aux_sym_10732 : AuxNs15 Ω R) (ge : AuxNs360 Ω R) (bi : auxDef_6619 Ω ψ) {j : Fin s × Fin r → R →ₐ[Ω] B} (pj : AuxNs216 j)
    {ι : (Λ × Fin s) × Fin r → R →ₐ[Ω] L} (h_step_20337 : AuxNs216 ι) (l : Λ) : ∃ (α : B →ₐ[F] L) (β : Φ F ψ j →+* Φ F ψ ι), (∀ i a, α (j i a) = (ι ∘ aux_sym_246 l) i a) ∧
      (∀ a, α (algebraMap Ω B a) = algebraMap Ω L a) ∧ ∀ a, algebraMap _ L (β a) = (α : B →+* L) (algebraMap _ B a) := by
  have := aux_sym_7755 F Ω
  obtain ⟨-, -, -, -, -, -, pB⟩ := hP.2 Ω R aux_sym_10732 ge B _ j pj
  obtain ⟨-, le, -⟩ := hC F Ω R aux_sym_10732 ge r ψ bi _ L ι h_step_20337
  obtain ⟨α, hα⟩ := pB L _ ι (aux_sym_246 l) h_step_20337
  exact ⟨α.restrictScalars F, ((α : B →+* L).comp (algebraMap (Φ F ψ j) B)).codRestrict _ fun a =>
    le _ (aux_sym_246 l) (aux_lem_18244 ψ (α.restrictScalars F) (j' := ι ∘ aux_sym_246 l) hα a a.2), hα, α.commutes, fun _ => rfl⟩

omit [CharZero F] [Algebra F Ω] [Algebra F R] [IsScalarTower F Ω R] [IsScalarTower F Ω B] [IsScalarTower F Ω L] in
theorem aux_sym_10405 {j : Fin s × Fin r → R →ₐ[Ω] B} {ι : (Λ × Fin s) × Fin r → R →ₐ[Ω] L} (α : Λ → B →ₐ[F] L) (hα : ∀ l i a, α l (j i a) = (ι ∘ aux_sym_246 l) i a)
    (π : Λ → Equiv.Perm (Fin s × Fin r)) : ∏ l, α l (aux_sym_1028 ψ (j ∘ π l) / aux_sym_1028 ψ j) = aux_sym_1028 ψ (ι ∘ aux_decl_29 π) / aux_sym_1028 ψ ι := by
  rw [Finset.prod_congr rfl fun l _ => aux_eq_lem_16259 ψ (α l) (hα l) (π l), Finset.prod_div_distrib, prod_eq_of_alg_hom_lem, prod_eq_of_alg_hom_lem_3 ψ ι]
end

theorem of_poly_aeval_lem_13 {K L : Type} [Field K] [Field L] [Algebra K L] {θ : L} {χ : Polynomial K} (h : adjoin K {θ} = ⊤) (m : χ.Monic) (e : Polynomial.aeval θ χ = 0) :
    Algebra.IsAlgebraic K L := ⟨fun x => of_ring_hom_alg_hom_lem_12 (F := K) (RingHom.id L) (S := {θ}) (fun a => isAlgebraic_algebraMap a) (by
    rintro _ rfl
    exact ⟨_, m.ne_zero, e⟩) ((aux_lem_18727 h).isAlgebraic x)⟩

set_option maxHeartbeats 400000 in
theorem aux_decl_21 (hP : auxDef_12860) (hD : auxDef_2625) (hC : auxDef_3520) {F Ω R B : Type} [Field F] [CharZero F] [Field Ω] [Field R] [Field B] [Algebra F Ω] [Algebra Ω R] [Algebra F R]
    [IsScalarTower F Ω R] [Algebra Ω B] [Algebra F B] [IsScalarTower F Ω B] (h_step_24963 : AuxNs15 F Ω) (aux_sym_10732 : AuxNs15 Ω R) (ge : AuxNs360 Ω R) {r : ℕ} {ψ : Fin r → R} (bi : auxDef_6619 Ω ψ)
    {m l s : ℕ} (c : ℕ) (hm : 0 < m) (b : Fin l → Ω) (hs : 4 ≤ s) (j : Fin s × Fin r → R →ₐ[Ω] B) (pj : AuxNs216 j) (al : Algebra.IsAlgebraic (Φ F ψ j) B) :
    ∃ M M' : ℕ, 0 < M ∧ auxDef_3532 F Ω R (((Fin M ⊕ Fin M') × Fin s) × Fin r) fun L _ _ _ _ ι => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → L) (D : σ → Derivation F L L)
      (g : Ω), g ≠ 0 → AuxStruct153 z D → (∀ π : Equiv.Perm (((Fin M ⊕ Fin M') × Fin s) × Fin r), AuxStruct77 D m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) (g • aux_sym_1028 ψ (ι ∘ π))) →
      auxDef_13048 F (Φ F ψ ι) ∧ Algebra.IsAlgebraic (Φ F ψ ι) L := by
  have := aux_sym_7755 F Ω
  have := aux_sym_7755 F (Φ F ψ j)
  obtain ⟨aux_sym_10569, -⟩ := hP.2 Ω R aux_sym_10732 ge B _ j pj
  obtain ⟨aux_sym_3336, -⟩ := hC F Ω R aux_sym_10732 ge r ψ bi _ B j pj
  have : FiniteDimensional (Φ F ψ j) B := AuxNs15.fin (AuxNs15.top (Φ F ψ j) (AuxNs15.trans h_step_24963 aux_sym_10569))
  obtain ⟨θ, χ, T, hT⟩ := aux_sym_2835 (K := Φ F ψ j) (algebraMap Ω B ∘ b)
  obtain ⟨C, f, aux_sym_1305, hf, hw⟩ := den (F := F) (fun π : Equiv.Perm (Fin s × Fin r) => aux_sym_1028 ψ (j ∘ π) / aux_sym_1028 ψ j)
    ⟨1, by simp only [Equiv.Perm.coe_one, Function.comp_id, div_self aux_sym_3336]⟩ (fun a : T => algebraMap _ B a.1) fun a => a.1.2
  have pos : 0 < C * m + m := Nat.add_pos_right _ hm
  refine ⟨C * m + m, c * C + c, pos, fun L _ _ _ _ ι h_step_20337 σ _ _ z D g aux_sym_6713 aux_sym_4243 hg => ?_⟩
  obtain ⟨aux_sym_3389, -⟩ := hC F Ω R aux_sym_10732 ge r ψ bi _ L ι h_step_20337
  choose α β hα cα hβ using aux_lem_221 (F := F) hP hC aux_sym_10732 ge bi pj h_step_20337
  choose l1 aux_sym_1247 aux_sym_2187 aux_sym_3490 using fun l => hT (Φ F ψ ι) L (β l) (α l) (hβ l)
  have top : ∀ l, adjoin (Φ F ψ ι) {(α l : B →+* L) θ} = ⊤ := fun l => gen hC aux_sym_10732 ge bi hs h_step_20337 l _ fun i a =>
    (congrArg (· ∈ adjoin (Φ F ψ ι) {(α l : B →+* L) θ}) (hα l i a)).mp (l1 l (j i a))
  have aux_sym_5290 := of_poly_aeval_lem_13 (top (.inl ⟨0, pos⟩)) (aux_sym_1247 _) (aux_sym_2187 _)
  obtain ⟨x, hx⟩ : ∃ x : Equiv.Perm (((Fin (C * m + m) ⊕ Fin (c * C + c)) × Fin s) × Fin r) → Φ F ψ ι, ∀ π, algebraMap _ L (x π) = aux_sym_1028 ψ (ι ∘ π) / aux_sym_1028 ψ ι :=
    ⟨fun π => ⟨aux_sym_1028 ψ (ι ∘ π) / aux_sym_1028 ψ ι, subset_adjoin _ _ ⟨π, rfl⟩⟩, fun _ => rfl⟩
  have aux_sym_6249 : adjoin F (range x) = ⊤ := eq_of_intermediate_field_lem_2 (E := Φ F ψ ι) rfl x (range_subset_iff.2 fun π => ⟨π, hx π⟩)
  have aux_sym_4746 : g • aux_sym_1028 ψ ι ≠ 0 := smul_ne_zero aux_sym_6713 aux_sym_3389
  have aux_sym_10825 : (g • aux_sym_1028 ψ ι) ^ C * (∏ l, α l f) * (g • aux_sym_1028 ψ ι) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ aux_sym_4746) (Finset.prod_ne_zero_iff.2 fun l _ => (map_ne_zero (α l)).2 aux_sym_1305)) aux_sym_4746
  have aux_sym_4369 : ∀ l, ∃ (θ : L) (χ : Polynomial (Φ F ψ ι)), adjoin (Φ F ψ ι) {θ} = ⊤ ∧ ∀ O, Over F O → (∀ a : T, algebraMap _ L (β l a) ∈ O) → aux_sym_9612 O θ χ :=
    fun l => ⟨_, _, top l, fun O _ h => ⟨aux_sym_1247 l, aux_sym_2187 l, (aux_sym_3490 l O).2 h⟩⟩
  refine ⟨hD F (Φ F ψ ι) L σ T _ z D x _ (fun l a => β (.inl l) a) _ aux_sym_4243 (aux_lem_18727 aux_sym_6249) aux_sym_5290 pos aux_sym_10825 (fun l => aux_sym_4369 (.inl l)) fun O o => ?_, aux_sym_5290⟩
  have h0 : ∀ π : Equiv.Perm _, aux_sym_6738 D O m (g • aux_sym_1028 ψ ι * (aux_sym_1028 ψ (ι ∘ π) / aux_sym_1028 ψ ι)) (ht (algebraMap Ω L ∘ b) O ^ c) := fun π => by
    rw [smul_mul_assoc, mul_div_cancel₀ _ aux_sym_3389]
    exact hg π O o
  have h1 : aux_sym_6738 D O m (g • aux_sym_1028 ψ ι) (ht (algebraMap Ω L ∘ b) O ^ c) := by
    have := hg 1 O o
    rwa [Equiv.Perm.coe_one, Function.comp_id] at this
  exact aux_sym_1573 o.2 α _ (algebraMap _ L ∘ x) _ (fun l => algebraMap _ L ∘ fun a : T => β l a) (fun l a => hβ l a) hf hw h1
    (fun π => by rw [Function.comp_apply, hx]; exact h0 π) (fun π => by rw [aux_sym_10405 α hα π]; exact h0 _) fun l => aux_sym_2116 (aux_le_lem_338 _ _) fun i =>
      (congrArg O.valuation (cα l (b i))).ge.trans ((aux_sym_3490 l O).1 _ (aux_le_lem_338 _ O) (aux_le_lem_7029 (algebraMap _ L ∘ fun a : T => β l a) O) i)

theorem aux_lem_31055 : aux_sym_9017.auxDef_11421 := by
  intro hF _ hR hP hD hN hC hU hB Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_step_24963 tb aux_sym_4243 ge gt
  classical
  have := aux_sym_7755 aux_sym_7787 Ω
  obtain ⟨m, hm, c, l, r, b, ψ, bi, hb⟩ := hB Ω R τ κ t y D h_step_24963 tb aux_sym_4243 ge gt
  let p : Set τ → Prop := fun A => ∀ (Λ : Type) [Fintype Λ], auxDef_3532 aux_sym_7787 Ω R (Λ × Fin r) fun L _ _ _ _ ι => AlgebraicIndepOn (Φ aux_sym_7787 ψ ι) (algebraMap Ω L ∘ t) A
  obtain ⟨A, -, aux_sym_4537⟩ := Finite.exists_le_maximal (p := p) (a := ∅) fun Λ _ L _ _ _ _ ι _ => algebraicIndependent_empty_type
  obtain ⟨F, n, s, e, hs, top, aux_sym_6664, h_step_55982⟩ := aux_sym_23 tb A
  have := aux_sym_7755 aux_sym_7787 F
  have aux_sym_6470 : ∀ (L : Type) [Field L] [Algebra Ω L], ∀ i ∈ A, algebraMap Ω L (t i) ∈ range (algebraMap F L) := fun L _ _ i hi =>
    ⟨s (e.symm ⟨i, hi⟩), congrArg (algebraMap Ω L) ((hs _).trans (by rw [e.apply_symm_apply]))⟩
  have aux_sym_8294 : ∀ (L : Type) [Field L] [Algebra Ω L] (E : IntermediateField F L), ∀ i ∈ A, IsAlgebraic E (algebraMap Ω L (t i)) := fun L _ _ E i hi => by
    obtain ⟨a, ha⟩ := aux_sym_6470 L i hi
    exact aux_sym_9163 (ha ▸ E.algebraMap_mem a)
  have ev : ∀ i, ∃ s₀, ∀ s ≥ s₀, ∀ (L : Type) [Field L] [Algebra Ω L] (ι : Fin s × Fin r → R →ₐ[Ω] L), AuxNs216 ι → IsAlgebraic (Φ F ψ ι) (algebraMap Ω L (t i)) := fun i => by
    by_cases hi : i ∈ A
    · exact ⟨0, fun s _ L _ _ ι _ => aux_sym_8294 L _ i hi⟩
    by_contra q
    refine hi (aux_sym_4537.2 (y := insert i A) (fun Λ _ L _ _ _ _ ι h_step_20337 => by_contra fun nd => q ⟨Fintype.card Λ, fun s hs L' _ _ ι' h_step_50878 => ?_⟩) (subset_insert _ _) (mem_insert _ _))
    obtain ⟨ε⟩ : Nonempty (Λ × Fin r ↪ Fin s × Fin r) := Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin s]; exact Nat.mul_le_mul_right _ hs)
    obtain ⟨-, -, -, -, -, -, aux_sym_1102⟩ := hP.2 Ω R aux_sym_4243.fg ge L _ ι h_step_20337
    obtain ⟨α, hα⟩ := aux_sym_1102 L' _ ι' ε h_step_50878
    obtain ⟨-, le, -⟩ := hC F Ω R aux_sym_4243.fg ge r ψ bi (Fin s) L' ι' h_step_50878
    have n1 : IsAlgebraic (adjoin (Φ aux_sym_7787 ψ ι) ((algebraMap Ω L ∘ t) '' A)) (algebraMap Ω L (t i)) :=
      isAlgebraic_adjoin_iff.2 (by_contra fun h => nd ((AlgebraicIndepOn.insert_iff hi).2 ⟨aux_sym_4537.1 Λ L ι h_step_20337, h⟩))
    have a1 : ∀ a : Φ aux_sym_7787 ψ ι, IsAlgebraic (Φ F ψ ι') ((α : L →+* L') (algebraMap _ L a)) := fun a =>
      aux_sym_9163 (le Λ ε (aux_lem_18244 ψ (α.restrictScalars F) (j' := ι' ∘ ε) hα a (aux_lem_32949 ψ F ι a a.2)))
    have a2 : ∀ a ∈ (algebraMap Ω L ∘ t) '' A, IsAlgebraic (Φ F ψ ι') ((α : L →+* L') a) := by
      rintro _ ⟨i', h, rfl⟩
      exact (congrArg (IsAlgebraic (Φ F ψ ι')) (α.commutes (t i'))).mpr (aux_sym_8294 L' _ i' h)
    exact (congrArg (IsAlgebraic (Φ F ψ ι')) (α.commutes (t i))).mp (of_ring_hom_alg_hom_lem_12 (α : L →+* L') a1 a2 n1)
  choose s₀ h₀ using ev
  obtain ⟨s₁, h₁⟩ := hU F Ω R aux_sym_4243.fg ge r ψ bi gt
  obtain ⟨N, h4, h5, aux_sym_10106⟩ : ∃ N, 4 ≤ N ∧ s₁ ≤ N ∧ ∀ i, s₀ i ≤ N :=
    ⟨4 + s₁ + Finset.univ.sup s₀, by omega, by omega, fun i => (Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_add_left _ _)⟩
  obtain ⟨B, _, _, j, pj⟩ := hP.1 Ω R aux_sym_4243.fg (Fin N × Fin r)
  have al : Algebra.IsAlgebraic (Φ F ψ j) B := by
    have a1 : ∀ d : aux_sym_7787, IsAlgebraic (Φ F ψ j) (algebraMap Ω B (algebraMap aux_sym_7787 Ω d)) := fun d => aux_sym_9163 ((Φ F ψ j).algebraMap_mem (algebraMap aux_sym_7787 F d))
    have a2 : ∀ a ∈ range t, IsAlgebraic (Φ F ψ j) (algebraMap Ω B a) := forall_mem_range.2 fun i => h₀ i N (aux_sym_10106 i) B j pj
    have a3 : ∀ a : Ω, IsAlgebraic (Φ F ψ j) (RingHom.id B (algebraMap Ω B a)) := fun a => of_ring_hom_alg_hom_lem_12 (algebraMap Ω B) a1 a2 (tb.isAlgebraic_field.isAlgebraic a)
    have aux_sym_6438 : Algebra.IsAlgebraic (adjoin Ω (Φ F ψ j : Set B)) B := h₁ N h5 B j pj
    exact ⟨fun x => of_ring_hom_alg_hom_lem_12 (RingHom.id B) a3 (fun x hx => aux_sym_9163 hx) (aux_sym_6438.isAlgebraic x)⟩
  obtain ⟨M, M', hM, aux_sym_6281⟩ := aux_decl_21 hP hD hC (AuxNs15.top F h_step_24963) aux_sym_4243.fg ge bi c hm b h4 j pj al
  obtain ⟨g, aux_sym_6713, hg⟩ := hb ((Fin M ⊕ Fin M') × Fin N)
  refine ⟨Fintype.card (((Fin M ⊕ Fin M') × Fin N) × Fin r), Fintype.card_pos_iff.2 ⟨((.inl ⟨0, hM⟩, ⟨0, by omega⟩), ⟨0, bi.1⟩)⟩, fun L _ _ _ _ ι₀ p₀ => ?_⟩
  obtain ⟨ι, h_step_20337⟩ : ∃ ι : ((Fin M ⊕ Fin M') × Fin N) × Fin r → R →ₐ[Ω] L, AuxNs216 ι := ⟨_, of_alg_hom_lem_101 p₀ (Fintype.equivFin _)⟩
  obtain ⟨fL, -, -, h_step_53533, -⟩ := hP.2 Ω R aux_sym_4243.fg ge L _ ι h_step_20337
  have aux_sym_3294 : AuxNs15 aux_sym_7787 L := AuxNs15.trans h_step_24963 fL
  obtain ⟨D', h_step_34257, -⟩ := (hF F L (AuxNs15.top F aux_sym_3294) _ (Z (fun i : ↥Aᶜ => t i) y ι) (alg_hom_lem_93 h_step_55982 (h_step_53533 κ y aux_sym_4243.tb))).1
  obtain ⟨g1, g2⟩ := aux_sym_6281 L ι h_step_20337 _ _ D' g aux_sym_6713 h_step_34257 fun π O o => by
    obtain ⟨-, -, -, h_step_29210, -⟩ := hP.2 Ω R aux_sym_4243.fg ge L _ (ι ∘ π) (of_alg_hom_lem_101 h_step_20337 π)
    obtain ⟨D₁, f₁, -⟩ := (hF aux_sym_7787 L aux_sym_3294 _ (Z t y (ι ∘ π)) (alg_hom_lem_93 tb (h_step_29210 κ y aux_sym_4243.tb))).1
    let ε := (Function.Embedding.subtype (· ∈ Aᶜ)).sumMap (π.symm.toEmbedding.prodMap (Function.Embedding.refl κ))
    have e1 : Z t y (ι ∘ π) ∘ ε = Z (fun i : ↥Aᶜ => t i) y ι := funext (by
      rintro (i | ⟨q, a⟩)
      · rfl
      · exact congrArg (fun q => ι q (y a)) (π.apply_symm_apply q))
    have e2 : ∀ i ∉ range ε, Z t y (ι ∘ π) i ∈ range (algebraMap F L) := by
      rintro (i | ⟨q, a⟩) h
      · exact aux_sym_6470 L i (by_contra fun hi => h ⟨.inl ⟨i, hi⟩, rfl⟩)
      · exact (h ⟨.inr (π q, a), congrArg (fun q => Sum.inr (q, a)) (π.symm_apply_apply q)⟩).elim
    exact ((hR aux_sym_7787 F L _ _ _ D₁ D' ε f₁ (by rw [e1]; exact h_step_34257) e2).2 O o _ _ _).1 (hg L _ (of_alg_hom_lem_101 h_step_20337 π) D₁ f₁ O o.aux_decl_44)
  have aux_sym_5436 : AlgebraicIndependent (Φ aux_sym_7787 ψ ι) (algebraMap F L ∘ s) := by
    have := AlgebraicIndependent.comp (aux_sym_4537.1 _ L ι h_step_20337) e e.injective
    rwa [show algebraMap F L ∘ s = _ from funext fun i => congrArg (algebraMap Ω L) (hs i)]
  obtain ⟨φ, h_step_7997, h_step_48764⟩ := aux_decl_202 (W := Φ aux_sym_7787 ψ ι) (E := Φ F ψ ι) rfl rfl aux_sym_6664 aux_sym_5436
  refine ⟨Φ aux_sym_7787 ψ ι, hN aux_sym_7787 F (Φ F ψ ι) (Φ aux_sym_7787 ψ ι) φ n s aux_sym_6664.1 top (intermediate_field_lem_23 (E := Φ aux_sym_7787 ψ ι) rfl) ⟨h_step_7997, h_step_48764⟩ g1, ⟨fun x => ?_⟩⟩
  have a1 : ∀ a : F, IsAlgebraic (adjoin Ω (Φ aux_sym_7787 ψ ι : Set L)) (RingHom.id L (algebraMap F L a)) := fun a => aux_sym_9163 (IntermediateField.algebraMap_mem _ (a : Ω))
  have a2 : ∀ a ∈ range fun π : Equiv.Perm _ => aux_sym_1028 ψ (ι ∘ π) / aux_sym_1028 ψ ι, IsAlgebraic (adjoin Ω (Φ aux_sym_7787 ψ ι : Set L)) (RingHom.id L a) :=
    fun a h => aux_sym_9163 (subset_adjoin Ω _ (subset_adjoin aux_sym_7787 _ h))
  exact of_ring_hom_alg_hom_lem_12 (RingHom.id L) a1 a2 (g2.isAlgebraic x)
end aux_sym_9017.AuxNs1946
