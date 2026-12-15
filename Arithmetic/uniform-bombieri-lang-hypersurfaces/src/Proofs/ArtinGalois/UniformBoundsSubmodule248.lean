import Proofs.MatrixLinear.UniformBoundsDerivDvd

set_option autoImplicit false
noncomputable section
namespace UniformBounds
open IntermediateField GT ArtinGaloisNs3042 MatrixLinearNs2160.MatrixLinearNs718.J Submodule Set
variable {k K Ω σ τ ι : Type} [Field k] [Field K] [Field Ω] [Algebra k K]
theorem submoduleDef_248 (k K : Type) [Field k] [Field K] [Algebra k K] [CharZero k] : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
section
variable [Algebra k Ω] [Algebra Ω K] [IsScalarTower k Ω K]
theorem ArtinGaloisNs.trans (a : ArtinGaloisNs k Ω) (b : ArtinGaloisNs Ω K) : ArtinGaloisNs k K :=
  have := fg_top_iff.1 a
  have := fg_top_iff.1 b
  fg_top_iff.2 (.comp k Ω K)
variable (Ω) in
theorem ArtinGaloisNs.top (a : ArtinGaloisNs k K) : ArtinGaloisNs Ω K :=
  have := fg_top_iff.1 a
  fg_top_iff.2 (.of_comp k Ω K)
theorem artin_galois_prop_lem_1352 {t : τ → Ω} {y : σ → K} (a : IsTranscendenceBasis k t) (b : IsTranscendenceBasis Ω y) :
    IsTranscendenceBasis k (Sum.elim (algebraMap Ω K ∘ t) y) := by
  have := (a.sumElim_comp b).comp_equiv (Equiv.sumComm τ σ)
  convert this using 1
  ext (i | i) <;> rfl
theorem MatrixLinearRingNs4.ideal_prime_eq_zero_lem {O : ValuationSubring K} (h : MatrixLinearRingNs4 Ω O) : MatrixLinearRingNs4 k O := ⟨h.1, fun c => IsScalarTower.algebraMap_apply k Ω K c ▸ h.2 _⟩
end
theorem ArtinGaloisNs.fin (f : ArtinGaloisNs k K) [Algebra.IsAlgebraic k K] : FiniteDimensional k K :=
  have := fg_top_iff.1 f
  Algebra.finite_of_essFiniteType_of_isAlgebraic
theorem val_le_lem_300 [Fintype ι] (O : ValuationSubring K) (b : ι → K) (i : ι) : O.valuation (b i) ≤ valDef_34 O b :=
  Finset.le_sup (f := fun i => O.valuation (b i)) (Finset.mem_univ i)
section
variable [Fintype ι] (b : ι → K) (O : ValuationSubring K)
theorem artin_galois_le_lem_100 : 1 ≤ ht b O := le_max_left _ _
theorem val_le_lem_114 : 0 < ht b O := zero_lt_one.trans_le (artin_galois_le_lem_100 b O)
theorem val_le_lem_190 (i : ι) : O.valuation (b i) ≤ ht b O := (val_le_lem_300 O b i).trans (le_max_right _ _)
variable {b O}
theorem val_iff_lem_104 {γ : O.ValueGroup} (h : 1 ≤ γ) (h' : ∀ i, O.valuation (b i) ≤ γ) : ht b O ≤ γ := max_le h (Finset.sup_le fun i _ => h' i)
theorem artin_galois_le_lem_3564 [Fintype τ] {b' : τ → K} (h : range b ⊆ range b') : ht b O ≤ ht b' O := val_iff_lem_104 (artin_galois_le_lem_100 _ _) fun i => by
  obtain ⟨j, e⟩ := h ⟨i, rfl⟩
  exact e ▸ val_le_lem_190 b' O j
variable (b O) in
theorem val_exists_lem_122 : ∃ β ∈ insert 1 (range b), β ≠ 0 ∧ O.valuation β = ht b O := by
  obtain ⟨β, m, h⟩ := exists_max_image (insert 1 (range b)) O.valuation ((finite_range b).insert 1) ⟨1, .inl rfl⟩
  have e : O.valuation β = ht b O := le_antisymm (by
    rcases m with rfl | ⟨i, rfl⟩
    exacts [(map_one _).trans_le (artin_galois_le_lem_100 _ _), val_le_lem_190 b O i]) (val_iff_lem_104 ((map_one _).ge.trans (h 1 (.inl rfl))) fun i => h _ (.inr ⟨i, rfl⟩))
  exact ⟨β, m, O.valuation.pos_iff.1 (e ▸ val_le_lem_114 b O), e⟩
end
variable [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} {O : ValuationSubring K} {m m' : ℕ} {g g' : K} {γ γ' : O.ValueGroup}
theorem ArtinGaloisNs1316.fin (h : ArtinGaloisNs1316 z D) : FiniteDimensional (adjoin k (range z)) K :=
  have := h.tb.isAlgebraic_field
  (ArtinGaloisNs.top _ h.fg).fin
theorem ArtinGaloisNs1316.sum_exists_lem_6 [CharZero k] (h : ArtinGaloisNs1316 z D) : Algebra.IsSeparable (adjoin k (range z)) K :=
  have := h.tb.isAlgebraic_field
  have := submoduleDef_248 k (adjoin k (range z))
  inferInstance
theorem ArtinGaloisNs1958.IsCoreArithmeticEqPred2 (a : ArtinGaloisNs1958 D O m g γ) (b : ArtinGaloisNs1958 D O m' g' γ') : ∃ u : σ → K, (∀ i, u i ∈ O) ∧ O.valuation g ≤ γ * O.valuation (IsDerivExistsPred14 D u) ^ m ∧
    O.valuation g' ≤ γ' * O.valuation (IsDerivExistsPred14 D u) ^ m' := by
  obtain ⟨u, p, q⟩ := a
  obtain ⟨u', p', q'⟩ := b
  rcases le_total (O.valuation (IsDerivExistsPred14 D u)) (O.valuation (IsDerivExistsPred14 D u')) with l | l
  exacts [⟨u', p', q.trans (mul_le_mul' le_rfl (pow_le_pow_left' l _)), q'⟩, ⟨u, p, q, q'.trans (mul_le_mul' le_rfl (pow_le_pow_left' l _))⟩]
theorem ArtinGaloisNs1958.add (a : ArtinGaloisNs1958 D O m g γ) (b : ArtinGaloisNs1958 D O m g' γ) : ArtinGaloisNs1958 D O m (g + g') γ :=
  (a.IsCoreArithmeticEqPred2 b).imp fun _ h => ⟨h.1, O.valuation.map_add_le h.2.1 h.2.2⟩
theorem ArtinGaloisNs1958.mul (a : ArtinGaloisNs1958 D O m g γ) (b : ArtinGaloisNs1958 D O m' g' γ') : ArtinGaloisNs1958 D O (m + m') (g * g') (γ * γ') :=
  (a.IsCoreArithmeticEqPred2 b).imp fun _ h => ⟨h.1, by rw [map_mul, pow_add, mul_mul_mul_comm]; exact mul_le_mul' h.2.1 h.2.2⟩
theorem ArtinGaloisNs1958.mono (a : ArtinGaloisNs1958 D O m g γ) (l : γ ≤ γ') : ArtinGaloisNs1958 D O m g γ' := a.imp fun _ h => ⟨h.1, h.2.trans (mul_le_mul' l le_rfl)⟩
theorem core_arithmetic_eq_zero_lem_680 : ArtinGaloisNs1958 D O 0 g γ ↔ O.valuation g ≤ γ := ⟨fun ⟨_, _, h⟩ => by simpa using h, fun h => ⟨0, fun _ => O.zero_mem, by simpa using h⟩⟩
theorem ArtinGaloisNs1958.smul (a : ArtinGaloisNs1958 D O m g γ) (l : O.valuation g' * γ ≤ γ') : ArtinGaloisNs1958 D O m (g' * g) γ' := by
  simpa using ((core_arithmetic_eq_zero_lem_680.2 le_rfl).mul a).mono l
theorem ArtinGaloisNs1958.pow (a : ArtinGaloisNs1958 D O m g γ) (n : ℕ) : ArtinGaloisNs1958 D O (n * m) (g ^ n) (γ ^ n) := by
  induction n with
  | zero => simpa using core_arithmetic_eq_zero_lem_680.2 (map_one _).le
  | succ n h => simpa only [pow_succ, Nat.succ_mul] using h.mul a
theorem sum_prod_mem_lem_148 (s : Finset ι) {m : ι → ℕ} {g : ι → K} {γ : ι → O.ValueGroup} (h : ∀ i ∈ s, ArtinGaloisNs1958 D O (m i) (g i) (γ i)) :
    ArtinGaloisNs1958 D O (∑ i ∈ s, m i) (∏ i ∈ s, g i) (∏ i ∈ s, γ i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using core_arithmetic_eq_zero_lem_680.2 (map_one _).le
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.prod_cons, Finset.prod_cons]
    exact (h i (Finset.mem_cons_self _ _)).mul (ih fun j l => h j (Finset.mem_cons_of_mem l))
variable (D m γ) in
def submoduleDef_152 (F : Type) [Field F] [Algebra F K] (o : Over F O) : Submodule F K where
  carrier := {g | ArtinGaloisNs1958 D O m g γ}
  add_mem' := ArtinGaloisNs1958.add
  zero_mem' := ⟨0, fun _ => O.zero_mem, by simp⟩
  smul_mem' c g h := (Algebra.smul_def c g).symm ▸ ArtinGaloisNs1958.smul h (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o c)))
section
variable {F : Type} [Field F] [Algebra F K] {o : Over F O} {U U' : Submodule F K}
theorem artin_galois_le_lem_2366 (a : U ≤ submoduleDef_152 D m γ F o) (b : U' ≤ submoduleDef_152 D m' γ' F o) : U * U' ≤ submoduleDef_152 D (m + m') (γ * γ') F o := mul_le.2 fun _ p _ q => ArtinGaloisNs1958.mul (a p) (b q)
theorem submodule_abs_le_lem_44 (a : U ≤ submoduleDef_152 D m γ F o) (n : ℕ) : U ^ n ≤ submoduleDef_152 D (n * m) (γ ^ n) F o := by
  induction n with
  | zero => simpa using show (1 : K) ∈ submoduleDef_152 D 0 1 F o from core_arithmetic_eq_zero_lem_680.2 (map_one _).le
  | succ n h => simpa only [pow_succ, Nat.succ_mul] using artin_galois_le_lem_2366 h a
end
variable (D m) in
def IsSubmoduleIffPred18 (w : ∀ O : ValuationSubring K, O.ValueGroup) : Submodule k K := ⨅ (O) (h : MatrixLinearRingNs4 k O), submoduleDef_152 D m (w O) k h.2
theorem submodule_iff_lem_30 {w : ∀ O : ValuationSubring K, O.ValueGroup} : g ∈ IsSubmoduleIffPred18 D m w ↔ ArtinGaloisNs636 D m w g := by
  simp only [IsSubmoduleIffPred18, Submodule.mem_iInf]; rfl
section
variable {R L κ I : Type} [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Algebra k L] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Fintype I] [DecidableEq I]
  {t : τ → Ω} {y : κ → R} {j : I → R →ₐ[Ω] L} {c c' l l' : ℕ} {b : Fin l → Ω} {b' : Fin l' → Ω} {f : L}
variable (k t y j m c b) in
def IsSubmoduleIffPred34 : Submodule k L := ⨅ (D) (_ : ArtinGaloisNs1316 (k := k) (Z t y j) D), IsSubmoduleIffPred18 D m fun O => ht (algebraMap Ω L ∘ b) O ^ c
theorem submodule_iff_lem_52 : f ∈ IsSubmoduleIffPred34 k m t y j c b ↔ CoreArithmeticNs3170 k t y j m c b f := by
  simp only [IsSubmoduleIffPred34, Submodule.mem_iInf, submodule_iff_lem_30]; rfl
theorem CoreArithmeticNs3170.mono (h : CoreArithmeticNs3170 k t y j m c b f) (p : c ≤ c') (q : range b ⊆ range b') : CoreArithmeticNs3170 k t y j m c' b' f := fun D a O o =>
  (h D a O o).mono ((pow_le_pow_left' (artin_galois_le_lem_3564 (by rw [range_comp, range_comp]; exact image_mono q)) _).trans (pow_le_pow_right₀ (artin_galois_le_lem_100 _ _) p))
end
theorem ArtinGaloisNs1316.ArtinGaloisStruct12 [CharZero k] [Algebra k Ω] [Algebra Ω K] [IsScalarTower k Ω K] [Fintype τ] [DecidableEq τ] {t : τ → Ω} {D₀ : τ → Derivation k Ω Ω} {y : σ → K}
    {D' : τ ⊕ σ → Derivation k K K} (a : ArtinGaloisNs1316 t D₀) (b : ArtinGaloisNs1316 (Sum.elim (algebraMap Ω K ∘ t) y) D') (c : Ω) :
    (∀ i, D' (.inl i) (algebraMap Ω K c) = algebraMap Ω K (D₀ i c)) ∧ ∀ i, D' (.inr i) (algebraMap Ω K c) = 0 := by
  have := a.sum_exists_lem_6
  have h := fun i => log_card_sum_le_lem a.dual (IsScalarTower.toAlgHom k Ω K) (D' i) c
  have e : ∀ i j, D' i (algebraMap Ω K (t j)) = if i = .inl j then 1 else 0 := fun i j => b.dual i (.inl j)
  exact ⟨fun i => (h _).trans (by simp [e]), fun i => (h _).trans (by simp [e])⟩
theorem artin_galois_eq_lem_3712 [Finite ι] (x : ι → K) : (coreArithmeticDef_62 k x).FG := fg_span (finite_range x)
theorem artin_galois_eq_lem_2874 [Finite ι] (d : σ → K → K) (x : ι → K) (θ : K) (a w : ℕ) : (IsMultiplicativeSpectrumPoint k d x θ a w).FG :=
  ((fg_span_singleton _).mul ((artin_galois_eq_lem_3712 _).pow _)).mul ((artin_galois_eq_lem_3712 _).pow _)
end UniformBounds
