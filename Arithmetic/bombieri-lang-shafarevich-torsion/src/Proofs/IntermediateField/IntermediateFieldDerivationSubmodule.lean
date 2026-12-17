import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly44

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017
open IntermediateField GT aux_sym_10583 AuxNs5267.aux_sym_2504.J Submodule Set
variable {k K Ω σ τ ι : Type} [Field k] [Field K] [Field Ω] [Algebra k K]
theorem aux_sym_7755 (k K : Type) [Field k] [Field K] [Algebra k K] [CharZero k] : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
section
variable [Algebra k Ω] [Algebra Ω K] [IsScalarTower k Ω K]
theorem AuxNs15.trans (a : AuxNs15 k Ω) (b : AuxNs15 Ω K) : AuxNs15 k K :=
  have := fg_top_iff.1 a
  have := fg_top_iff.1 b
  fg_top_iff.2 (.comp k Ω K)
variable (Ω) in
theorem AuxNs15.top (a : AuxNs15 k K) : AuxNs15 Ω K :=
  have := fg_top_iff.1 a
  fg_top_iff.2 (.of_comp k Ω K)
theorem alg_hom_lem_93 {t : τ → Ω} {y : σ → K} (a : IsTranscendenceBasis k t) (b : IsTranscendenceBasis Ω y) :
    IsTranscendenceBasis k (Sum.elim (algebraMap Ω K ∘ t) y) := by
  have := (a.sumElim_comp b).comp_equiv (Equiv.sumComm τ σ)
  convert this using 1
  ext (i | i) <;> rfl
theorem aux_sym_10287.aux_decl_44 {O : ValuationSubring K} (h : aux_sym_10287 Ω O) : aux_sym_10287 k O := ⟨h.1, fun c => IsScalarTower.algebraMap_apply k Ω K c ▸ h.2 _⟩
end
theorem AuxNs15.fin (f : AuxNs15 k K) [Algebra.IsAlgebraic k K] : FiniteDimensional k K :=
  have := fg_top_iff.1 f
  Algebra.finite_of_essFiniteType_of_isAlgebraic
theorem aux_le_lem_10472 [Fintype ι] (O : ValuationSubring K) (b : ι → K) (i : ι) : O.valuation (b i) ≤ aux_sym_9734 O b :=
  Finset.le_sup (f := fun i => O.valuation (b i)) (Finset.mem_univ i)
section
variable [Fintype ι] (b : ι → K) (O : ValuationSubring K)
theorem aux_le_lem_338 : 1 ≤ ht b O := le_max_left _ _
theorem aux_lt_lem_574 : 0 < ht b O := zero_lt_one.trans_le (aux_le_lem_338 b O)
theorem aux_le_lem_7029 (i : ι) : O.valuation (b i) ≤ ht b O := (aux_le_lem_10472 O b i).trans (le_max_right _ _)
variable {b O}
theorem aux_sym_2116 {γ : O.ValueGroup} (h : 1 ≤ γ) (h' : ∀ i, O.valuation (b i) ≤ γ) : ht b O ≤ γ := max_le h (Finset.sup_le fun i _ => h' i)
theorem aux_lem_31587 [Fintype τ] {b' : τ → K} (h : range b ⊆ range b') : ht b O ≤ ht b' O := aux_sym_2116 (aux_le_lem_338 _ _) fun i => by
  obtain ⟨j, e⟩ := h ⟨i, rfl⟩
  exact e ▸ aux_le_lem_7029 b' O j
variable (b O) in
theorem aux_ne_zero_lem_662 : ∃ β ∈ insert 1 (range b), β ≠ 0 ∧ O.valuation β = ht b O := by
  obtain ⟨β, m, h⟩ := exists_max_image (insert 1 (range b)) O.valuation ((finite_range b).insert 1) ⟨1, .inl rfl⟩
  have e : O.valuation β = ht b O := le_antisymm (by
    rcases m with rfl | ⟨i, rfl⟩
    exacts [(map_one _).trans_le (aux_le_lem_338 _ _), aux_le_lem_7029 b O i]) (aux_sym_2116 ((map_one _).ge.trans (h 1 (.inl rfl))) fun i => h _ (.inr ⟨i, rfl⟩))
  exact ⟨β, m, O.valuation.pos_iff.1 (e ▸ aux_lt_lem_574 b O), e⟩
end
variable [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} {O : ValuationSubring K} {m m' : ℕ} {g g' : K} {γ γ' : O.ValueGroup}
theorem AuxStruct153.fin (h : AuxStruct153 z D) : FiniteDimensional (adjoin k (range z)) K :=
  have := h.tb.isAlgebraic_field
  (AuxNs15.top _ h.fg).fin
theorem AuxStruct153.aux_decl_321 [CharZero k] (h : AuxStruct153 z D) : Algebra.IsSeparable (adjoin k (range z)) K :=
  have := h.tb.isAlgebraic_field
  have := aux_sym_7755 k (adjoin k (range z))
  inferInstance
theorem aux_sym_6738.aux_sym_105 (a : aux_sym_6738 D O m g γ) (b : aux_sym_6738 D O m' g' γ') : ∃ u : σ → K, (∀ i, u i ∈ O) ∧ O.valuation g ≤ γ * O.valuation (aux_sym_7980 D u) ^ m ∧
    O.valuation g' ≤ γ' * O.valuation (aux_sym_7980 D u) ^ m' := by
  obtain ⟨u, p, q⟩ := a
  obtain ⟨u', p', q'⟩ := b
  rcases le_total (O.valuation (aux_sym_7980 D u)) (O.valuation (aux_sym_7980 D u')) with l | l
  exacts [⟨u', p', q.trans (mul_le_mul' le_rfl (pow_le_pow_left' l _)), q'⟩, ⟨u, p, q, q'.trans (mul_le_mul' le_rfl (pow_le_pow_left' l _))⟩]
theorem aux_sym_6738.add (a : aux_sym_6738 D O m g γ) (b : aux_sym_6738 D O m g' γ) : aux_sym_6738 D O m (g + g') γ :=
  (a.aux_sym_105 b).imp fun _ h => ⟨h.1, O.valuation.map_add_le h.2.1 h.2.2⟩
theorem aux_sym_6738.mul (a : aux_sym_6738 D O m g γ) (b : aux_sym_6738 D O m' g' γ') : aux_sym_6738 D O (m + m') (g * g') (γ * γ') :=
  (a.aux_sym_105 b).imp fun _ h => ⟨h.1, by rw [map_mul, pow_add, mul_mul_mul_comm]; exact mul_le_mul' h.2.1 h.2.2⟩
theorem aux_sym_6738.mono (a : aux_sym_6738 D O m g γ) (l : γ ≤ γ') : aux_sym_6738 D O m g γ' := a.imp fun _ h => ⟨h.1, h.2.trans (mul_le_mul' l le_rfl)⟩
theorem aux_sym_7083 : aux_sym_6738 D O 0 g γ ↔ O.valuation g ≤ γ := ⟨fun ⟨_, _, h⟩ => by simpa using h, fun h => ⟨0, fun _ => O.zero_mem, by simpa using h⟩⟩
theorem aux_sym_6738.smul (a : aux_sym_6738 D O m g γ) (l : O.valuation g' * γ ≤ γ') : aux_sym_6738 D O m (g' * g) γ' := by
  simpa using ((aux_sym_7083.2 le_rfl).mul a).mono l
theorem aux_sym_6738.pow (a : aux_sym_6738 D O m g γ) (n : ℕ) : aux_sym_6738 D O (n * m) (g ^ n) (γ ^ n) := by
  induction n with
  | zero => simpa using aux_sym_7083.2 (map_one _).le
  | succ n h => simpa only [pow_succ, Nat.succ_mul] using h.mul a
theorem sum_prod_mem_of_finset_lem_35 (s : Finset ι) {m : ι → ℕ} {g : ι → K} {γ : ι → O.ValueGroup} (h : ∀ i ∈ s, aux_sym_6738 D O (m i) (g i) (γ i)) :
    aux_sym_6738 D O (∑ i ∈ s, m i) (∏ i ∈ s, g i) (∏ i ∈ s, γ i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using aux_sym_7083.2 (map_one _).le
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.prod_cons, Finset.prod_cons]
    exact (h i (Finset.mem_cons_self _ _)).mul (ih fun j l => h j (Finset.mem_cons_of_mem l))
variable (D m γ) in
def submoduleDef_60 (F : Type) [Field F] [Algebra F K] (o : Over F O) : Submodule F K where
  carrier := {g | aux_sym_6738 D O m g γ}
  add_mem' := aux_sym_6738.add
  zero_mem' := ⟨0, fun _ => O.zero_mem, by simp⟩
  smul_mem' c g h := (Algebra.smul_def c g).symm ▸ aux_sym_6738.smul h (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o c)))
section
variable {F : Type} [Field F] [Algebra F K] {o : Over F O} {U U' : Submodule F K}
theorem aux_le_lem_6657 (a : U ≤ submoduleDef_60 D m γ F o) (b : U' ≤ submoduleDef_60 D m' γ' F o) : U * U' ≤ submoduleDef_60 D (m + m') (γ * γ') F o := mul_le.2 fun _ p _ q => aux_sym_6738.mul (a p) (b q)
theorem aux_le_lem_6545 (a : U ≤ submoduleDef_60 D m γ F o) (n : ℕ) : U ^ n ≤ submoduleDef_60 D (n * m) (γ ^ n) F o := by
  induction n with
  | zero => simpa using show (1 : K) ∈ submoduleDef_60 D 0 1 F o from aux_sym_7083.2 (map_one _).le
  | succ n h => simpa only [pow_succ, Nat.succ_mul] using aux_le_lem_6657 h a
end
variable (D m) in
def submoduleIInfDef_3 (w : ∀ O : ValuationSubring K, O.ValueGroup) : Submodule k K := ⨅ (O) (h : aux_sym_10287 k O), submoduleDef_60 D m (w O) k h.2
theorem aux_iff_lem_279 {w : ∀ O : ValuationSubring K, O.ValueGroup} : g ∈ submoduleIInfDef_3 D m w ↔ AuxStruct77 D m w g := by
  simp only [submoduleIInfDef_3, Submodule.mem_iInf]; rfl
section
variable {R L κ I : Type} [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Algebra k L] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Fintype I] [DecidableEq I]
  {t : τ → Ω} {y : κ → R} {j : I → R →ₐ[Ω] L} {c c' l l' : ℕ} {b : Fin l → Ω} {b' : Fin l' → Ω} {f : L}
variable (k t y j m c b) in
def submoduleAlgHomIInfDef : Submodule k L := ⨅ (D) (_ : AuxStruct153 (k := k) (Z t y j) D), submoduleIInfDef_3 D m fun O => ht (algebraMap Ω L ∘ b) O ^ c
theorem aux_iff_lem_545 : f ∈ submoduleAlgHomIInfDef k m t y j c b ↔ aux_sym_8606 k t y j m c b f := by
  simp only [submoduleAlgHomIInfDef, Submodule.mem_iInf, aux_iff_lem_279]; rfl
theorem aux_sym_8606.mono (h : aux_sym_8606 k t y j m c b f) (p : c ≤ c') (q : range b ⊆ range b') : aux_sym_8606 k t y j m c' b' f := fun D a O o =>
  (h D a O o).mono ((pow_le_pow_left' (aux_lem_31587 (by rw [range_comp, range_comp]; exact image_mono q)) _).trans (pow_le_pow_right₀ (aux_le_lem_338 _ _) p))
end
theorem AuxStruct153.aux_sym_363 [CharZero k] [Algebra k Ω] [Algebra Ω K] [IsScalarTower k Ω K] [Fintype τ] [DecidableEq τ] {t : τ → Ω} {D₀ : τ → Derivation k Ω Ω} {y : σ → K}
    {D' : τ ⊕ σ → Derivation k K K} (a : AuxStruct153 t D₀) (b : AuxStruct153 (Sum.elim (algebraMap Ω K ∘ t) y) D') (c : Ω) :
    (∀ i, D' (.inl i) (algebraMap Ω K c) = algebraMap Ω K (D₀ i c)) ∧ ∀ i, D' (.inr i) (algebraMap Ω K c) = 0 := by
  have := a.aux_decl_321
  have h := fun i => aux_decl_49 a.dual (IsScalarTower.toAlgHom k Ω K) (D' i) c
  have e : ∀ i j, D' i (algebraMap Ω K (t j)) = if i = .inl j then 1 else 0 := fun i j => b.dual i (.inl j)
  exact ⟨fun i => (h _).trans (by simp [e]), fun i => (h _).trans (by simp [e])⟩
theorem aux_lem_12050 [Finite ι] (x : ι → K) : (aux_sym_251 k x).FG := fg_span (finite_range x)
theorem aux_lem_9380 [Finite ι] (d : σ → K → K) (x : ι → K) (θ : K) (a w : ℕ) : (aux_sym_5458 k d x θ a w).FG :=
  ((fg_span_singleton _).mul ((aux_lem_12050 _).pow _)).mul ((aux_lem_12050 _).pow _)
end aux_sym_9017
