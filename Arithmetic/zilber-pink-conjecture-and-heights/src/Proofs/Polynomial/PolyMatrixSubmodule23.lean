import Proofs.Padic.PadicPolyMatrixEq12
import Proofs.NumberField.NumberFieldPolyMatrix37

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.aux_sym_4990
open Matrix Polynomial
open L (aux_sym_10576)
open E (AuxStruct297)
open aux_sym_10278 (aux_sym_9701)

abbrev aux_sym_5908 := ℂ ≃+* ℂ
section
variable {F : AuxStruct297} {σ τ ρ : aux_sym_5908} {a c : Type}
theorem eq_of_matrix_complex_lem_172 {A : Matrix a c ℂ} (h : matrixComplexDef_135 F A) (e : aux_sym_9214 F σ τ) : A.map σ = A.map τ := Matrix.ext fun i j => e _ (h i j)
theorem aux_lem_13693 : aux_sym_9214 F σ σ := fun _ _ => rfl
theorem aux_lem_13730 (e : aux_sym_9214 F σ τ) : aux_sym_9214 F τ σ := fun z m => (e z m).symm
theorem aux_lem_31853 (e : aux_sym_9214 F σ τ) (e' : aux_sym_9214 F τ ρ) : aux_sym_9214 F σ ρ := fun z m => (e z m).trans (e' z m)
theorem complex_iff_lem_13 : aux_sym_9214 F (σ.trans τ.symm) (.refl ℂ) ↔ aux_sym_9214 F σ τ := forall₂_congr fun _ _ => τ.symm_apply_eq
theorem aux_lem_18471 {b : Type} [Fintype b] {A : Matrix a b ℂ} {B : Matrix b c ℂ} (p : matrixComplexDef_135 F A) (q : matrixComplexDef_135 F B) : matrixComplexDef_135 F (A * B) :=
  fun i j => sum_mem fun k _ => mul_mem (p i k) (q k j)
theorem eq_of_complex_lem_505 (σ : aux_sym_5908) (x : a → ℂ) : σ ∘ σ.symm ∘ x = x := funext fun _ => σ.apply_symm_apply _
theorem aux_lem_16800 (σ : aux_sym_5908) (A : Matrix a c ℂ) : (A.map σ.symm).map σ = A := Matrix.ext fun _ _ => σ.apply_symm_apply _
theorem aux_sym_1716 (σ ρ : aux_sym_5908) (A : Matrix a c ℂ) : (A.map (σ.trans ρ.symm)).map ρ = A.map σ := aux_lem_16800 ρ (A.map σ)
theorem eq_of_matrix_lem_109 (σ : aux_sym_5908) (A : Matrix a c ℚ) : (aux_sym_9701 A).map σ = aux_sym_9701 A := Matrix.ext fun _ _ => map_ratCast σ _
theorem aux_lem_7480 {n : ℕ} {U : aux_sym_5898 n} (σ : aux_sym_5908) {x : aux_sym_3583 n ℂ} (m : x ∈ aux_sym_13 U) : σ ∘ x ∈ aux_sym_13 U := by
  refine Submodule.span_induction (p := fun x _ => σ ∘ x ∈ aux_sym_13 U) ?_ (by simp [aux_decl_40]) (fun x y _ _ p q => aux_eq_lem_189 σ x y ▸ add_mem p q)
    (fun t x _ p => aux_eq_lem_15398 σ t x ▸ Submodule.smul_mem _ _ p) m
  rintro _ ⟨y, p, rfl⟩
  exact Submodule.subset_span ⟨y, p, funext fun i => by simp [aux_sym_135, aux_sym_8218]⟩
variable {l : ℕ} [Fact l.Prime] {v : aux_sym_360 l}
theorem complex_lem_135 : v.AuxNs399 (.refl ℂ) := fun _ => rfl
theorem aux_lem_8485 (h : v.AuxNs399 ρ) : v.AuxNs399 ρ.symm := fun a => ρ.symm_apply_eq.2 (h a).symm
theorem aux_lem_4443 (h : v.AuxNs399 ρ) (h' : v.AuxNs399 τ) : v.AuxNs399 (ρ.trans τ) := fun a => (congrArg τ (h a)).trans (h' a)
theorem aux_eq_lem_10537 (h : v.AuxNs399 ρ) (y : a → ℚ_[l]) : ρ ∘ v.κ ∘ y = v.κ ∘ y := funext fun _ => h _
theorem aux_lem_31347 (h : v.AuxNs399 ρ) (A : Matrix a c ℚ_[l]) : (A.map v.κ).map ρ = A.map v.κ := Matrix.ext fun _ _ => h _
theorem iff_of_complex_lem_92 (h : v.AuxNs399 ρ) {r : ℝ} {y : a → ℂ} : AuxNs34 v.toVal r (ρ ∘ y) ↔ AuxNs34 v.toVal r y :=
  forall_congr' fun i => by rw [Function.comp_apply, v.iso ρ h]
theorem iff_of_matrix_complex_lem_12 (h : v.AuxNs399 ρ) {r : ℝ} {A : Matrix a c ℂ} : aux_sym_8736 v.toVal r (A.map ρ) ↔ aux_sym_8736 v.toVal r A := forall_congr' fun _ => iff_of_complex_lem_92 h
theorem aux_iff_lem_280 {r : ℝ} {y : a → ℚ_[l]} : AuxNs34 v.toVal r (v.κ ∘ y) ↔ AuxNs34 (aux_sym_10744 l) r y :=
  forall_congr' fun i => by rw [Function.comp_apply, v.nm]; rfl
theorem iff_of_matrix_lem_31 {r : ℝ} {A : Matrix a c ℚ_[l]} : aux_sym_8736 v.toVal r (A.map v.κ) ↔ aux_sym_8736 (aux_sym_10744 l) r A := forall_congr' fun _ => aux_iff_lem_280
theorem aux_eq_lem_2129 {n : ℕ} (g : aux_sym_5566 n) : (aux_sym_8265 l g).1.map v.κ = aux_sym_9701 g.1 := Matrix.ext fun _ _ => map_ratCast v.κ _
abbrev aux_sym_7508 (v : aux_sym_360 l) (F : AuxStruct297) (σ : aux_sym_5908) : Prop := ∃ ρ, v.AuxNs399 ρ ∧ aux_sym_9214 F σ ρ
theorem aux_iff_lem_70 (e : aux_sym_9214 F σ τ) : aux_sym_7508 v F σ ↔ aux_sym_7508 v F τ :=
  exists_congr fun _ => and_congr_right' ⟨aux_lem_31853 (aux_lem_13730 e), aux_lem_31853 e⟩
theorem aux_iff_lem_1746 (h : v.AuxNs399 ρ) : aux_sym_7508 v F (σ.trans ρ) ↔ aux_sym_7508 v F σ :=
  ⟨fun ⟨τ, p, q⟩ => ⟨τ.trans ρ.symm, aux_lem_4443 p (aux_lem_8485 h), fun z m => ρ.eq_symm_apply.2 (q z m)⟩,
    fun ⟨τ, p, q⟩ => ⟨τ.trans ρ, aux_lem_4443 p h, fun z m => congrArg ρ (q z m)⟩⟩
end

variable {D D₁ : AuxStruct54} {F : AuxStruct297} {ε : aux_sym_5046 D.n ℂ} {q : ℕ} (b : aux_sym_7990 D D₁ F ε q) {a : Type}
theorem aux_sym_4775 (σ : aux_sym_5908) : b.J'.map σ * b.J.map σ = ε.map σ := by rw [← aux_decl_370, b.aux_sym_4775.1]
theorem aux_sym_641 (σ : aux_sym_5908) : b.J.map σ * ε.map σ = b.J.map σ := by rw [← aux_decl_370, b.aux_sym_4775.2.1]
theorem aux_sym_7117 (σ : aux_sym_5908) : ε.map σ * b.J'.map σ = b.J'.map σ := by rw [← aux_decl_370, b.aux_sym_4775.2.2.1]
theorem aux_sym_7980 (σ : aux_sym_5908) : b.J.map σ * b.J'.map σ ∈ aux_sym_5619 D₁.L ℂ := aux_decl_370 σ b.J b.J' ▸ aux_lem_18597 σ b.aux_sym_4775.2.2.2.2.1
theorem aux_sym_8686 {σ τ : aux_sym_5908} (h : ¬ aux_sym_9214 F τ σ) : b.J'.map σ * b.J.map τ = 0 := by
  rw [← aux_sym_1716 τ σ, ← aux_decl_370, (b.rat.2.2.2.2.1 _).1 (mt complex_iff_lem_13.1 h), aux_lem_419]
theorem aux_sym_5112 : ∑ σ ∈ b.s, b.J.map σ * b.J'.map σ = 1 := by simpa only [aux_decl_370] using b.rat.2.2.2.2.2
theorem aux_sym_5377 (A : Matrix (Fin D₁.n) a ℂ) : A = ∑ σ ∈ b.s, b.J.map σ * (b.J'.map σ * A) := by
  simp only [← Matrix.mul_assoc]; rw [← Matrix.sum_mul, aux_sym_5112, Matrix.one_mul]
theorem aux_sym_1898 (y : aux_sym_3583 D₁.n ℂ) : y = ∑ σ ∈ b.s, b.J.map σ *ᵥ b.J'.map σ *ᵥ y := by
  simp only [mulVec_mulVec]; rw [← sum_mulVec, aux_sym_5112, one_mulVec]
theorem eq_of_matrix_complex_lem_149 {A B : Matrix (Fin D₁.n) a ℂ} (h : ∀ σ : aux_sym_5908, b.J'.map σ * A = b.J'.map σ * B) : A = B := by
  rw [aux_sym_5377 b A, aux_sym_5377 b B]; simp only [h]
theorem eq_of_complex_lem_422 {x y : aux_sym_3583 D₁.n ℂ} (h : ∀ σ : aux_sym_5908, b.J'.map σ *ᵥ x = b.J'.map σ *ᵥ y) : x = y := by
  rw [aux_sym_1898 b x, aux_sym_1898 b y]; simp only [h]
theorem aux_eq_lem_959 (σ : aux_sym_5908) (x : aux_sym_3583 D.n ℂ) : ad D₁.L ℂ (b.J.map σ *ᵥ x) = b.J.map σ * ad D.L ℂ x * b.J'.map σ := by
  rw [← eq_of_complex_lem_505 σ x, ← aux_sym_192, ← aux_decl_282, ← aux_decl_282, ← aux_decl_370, ← aux_decl_370, b.aux_sym_4775.2.2.2.2.2.2]
theorem aux_sym_158 {A : aux_sym_5046 D₁.n ℂ} (σ : aux_sym_5908) (h : b.J.map σ * b.J'.map σ * A = A * (b.J.map σ * b.J'.map σ)) :
    b.J'.map σ * A = b.J'.map σ * A * b.J.map σ * b.J'.map σ := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_4775, aux_sym_7117]
theorem up {A : aux_sym_5566 D₁.n} {A₀ : aux_sym_5046 D.n ℂ} (h : b.aux_sym_10408 A A₀) (σ : aux_sym_5908) : b.J'.map σ * aux_sym_9701 A.1 = A₀.map σ * b.J'.map σ := by
  rw [← eq_of_matrix_lem_109 σ, ← aux_decl_370, h.2, aux_decl_370]
section
variable (hε : ε ∈ aux_sym_5619 D.L ℂ)
include hε
theorem hom (σ : aux_sym_5908) (y : aux_sym_3583 D₁.n ℂ) : b.J'.map σ * ad D₁.L ℂ y = ad D.L ℂ (b.J'.map σ *ᵥ y) * b.J'.map σ := by
  have := congrArg (b.J'.map σ * ·) (aux_eq_lem_959 b σ (b.J'.map σ *ᵥ y))
  simp only [mulVec_mulVec, aux_eq_lem_1350 (aux_sym_7980 b σ), ← Matrix.mul_assoc, aux_sym_4775, aux_sym_7117] at this
  rw [this, aux_lem_18597 σ hε, Matrix.mul_assoc, aux_sym_7117]
theorem hom' (σ : aux_sym_5908) (y : aux_sym_3583 D₁.n ℂ) : b.J.map σ * ad D.L ℂ (b.J'.map σ *ᵥ y) = ad D₁.L ℂ y * b.J.map σ := by
  have := congrArg (· * b.J.map σ) (aux_eq_lem_959 b σ (b.J'.map σ *ᵥ y))
  simp only [mulVec_mulVec, aux_eq_lem_1350 (aux_sym_7980 b σ), aux_sym_7980 b σ y, Matrix.mul_assoc, aux_sym_4775, aux_sym_641] at this
  rw [this, ← aux_lem_18597 σ hε, ← Matrix.mul_assoc, aux_sym_641]
theorem complex_sum_eq_lem_49 : aux_sym_9261 D₁.L ℂ = ∑ σ ∈ b.s, (b.J'.map σ)ᵀ * aux_sym_9261 D.L ℂ * b.J'.map σ := aux_sym_6671.L.aux_lem_10768 fun x y => by
  rw [aux_sym_6671.L.trace_eq_lem_82, aux_sym_5377 b (_ * _), trace_sum, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, aux_sym_6671.L.trace_eq_lem_82, trace_mul_comm, ← Matrix.mul_assoc,
    hom b hε, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (b.J.map σ), hom b hε, Matrix.mul_assoc, aux_sym_4775, ← aux_lem_18597 σ hε,
    ← aux_eq_lem_1350 (aux_lem_18597 σ hε), mulVec_mulVec, aux_sym_7117]
theorem complex_eq_lem_604 {A : aux_sym_5046 D₁.n ℂ} (h : ∀ σ : aux_sym_5908, ∃ B, b.J'.map σ * A = B * b.J'.map σ ∧ Bᵀ * aux_sym_9261 D.L ℂ = aux_sym_9261 D.L ℂ * B) :
    Aᵀ * aux_sym_9261 D₁.L ℂ = aux_sym_9261 D₁.L ℂ * A := by
  rw [complex_sum_eq_lem_49 b hε, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  obtain ⟨B, p, r⟩ := h σ
  rw [Matrix.mul_assoc _ _ A, p, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, p, transpose_mul, Matrix.mul_assoc _ Bᵀ, r]
  simp only [Matrix.mul_assoc]
theorem of_complex_lem_97 {c : ℕ} {y : aux_sym_3583 D₁.n ℂ} (h : ∀ σ : aux_sym_5908, aux_sym_9732 D.L c (b.J'.map σ *ᵥ y)) : aux_sym_9732 D₁.L c y := finset_aeval_iff_lem.2 <| eq_of_matrix_complex_lem_149 b fun σ => by
  rw [aux_sym_8248 (hom b hε σ y), finset_aeval_iff_lem.1 (h σ), Matrix.zero_mul, Matrix.mul_zero]
end

variable {l : ℕ} [Fact l.Prime] {v : aux_sym_360 l}
theorem of_matrix_complex_lem_84 {r : ℝ} (aux_sym_6612 : 0 ≤ r) {A : Matrix (Fin D₁.n) a ℂ} (h : ∀ σ : aux_sym_5908, aux_sym_8736 v.toVal r (b.J'.map σ * A)) :
    aux_sym_8736 v.toVal (l ^ q.factorization l * r) A := fun i j => by
  rw [aux_sym_5377 b A, Matrix.sum_apply]
  exact aux_le_lem_93 _ (by positivity) fun σ _ => (of_matrix_ring_hom_lem_6 v b.aux_sym_10091.2.1 b.rat.2.2.1 σ).mul (h σ) (by positivity) aux_sym_6612 i j
theorem aux_lem_24564 {r : ℝ} (aux_sym_6612 : 0 ≤ r) {y : aux_sym_3583 D₁.n ℂ} (h : ∀ σ : aux_sym_5908, AuxNs34 v.toVal r (b.J'.map σ *ᵥ y)) :
    AuxNs34 v.toVal (l ^ q.factorization l * r) y := fun i => of_matrix_complex_lem_84 b aux_sym_6612 (A := of fun i (_ : Unit) => y i) (fun σ i _ => h σ i) i ()
theorem aux_sym_3510 {σ ρ : aux_sym_5908} (h : v.AuxNs399 ρ) (e : aux_sym_9214 F σ ρ) (A : Matrix (Fin D₁.n) a ℚ_[l]) :
    b.J'.map σ * A.map v.κ = (b.J' * A.map v.κ).map ρ := by rw [aux_decl_370, aux_lem_31347 h, eq_of_matrix_complex_lem_172 b.rat.2.1 e]
theorem aux_eq_lem_4037 {σ ρ : aux_sym_5908} (h : v.AuxNs399 ρ) (e : aux_sym_9214 F σ ρ) (y : aux_sym_3583 D₁.n ℚ_[l]) :
    b.J'.map σ *ᵥ (v.κ ∘ y) = ρ ∘ (b.J' *ᵥ (v.κ ∘ y)) := by rw [aux_sym_192, aux_eq_lem_10537 h, eq_of_matrix_complex_lem_172 b.rat.2.1 e]
theorem aux_decl_209 (φ : aux_sym_5908 → aux_sym_3583 D.n ℂ) (h1 : ∀ σ τ, aux_sym_9214 F σ τ → φ σ = φ τ) (h2 : ∀ σ ρ, v.AuxNs399 ρ → φ (σ.trans ρ) = ρ ∘ φ σ)
    (h3 : ∀ σ : aux_sym_5908, ε.map σ *ᵥ φ σ = φ σ) : ∃ y : aux_sym_3583 D₁.n ℚ_[l], ∀ σ : aux_sym_5908, b.J'.map σ *ᵥ (v.κ ∘ y) = φ σ := by
  have p (σ : aux_sym_5908) : b.J'.map σ *ᵥ ∑ τ ∈ b.s, b.J.map τ *ᵥ φ τ = φ σ := by
    obtain ⟨τ, ⟨m, e⟩, u⟩ := (b.rat.2.2.2.2.1 σ).2
    rw [mulVec_sum, Finset.sum_eq_single_of_mem τ m fun μ m' n => by
      rw [mulVec_mulVec, aux_sym_8686 b fun e' => n (u μ ⟨m', aux_lem_13730 e'⟩), zero_mulVec], ← h1 σ τ e, ← eq_of_matrix_complex_lem_172 b.rat.1 e, mulVec_mulVec, aux_sym_4775, h3]
  generalize ∑ τ ∈ b.s, b.J.map τ *ᵥ φ τ = Y at p
  have r (ρ : aux_sym_5908) (h : v.AuxNs399 ρ) : ρ ∘ Y = Y := eq_of_complex_lem_422 b fun σ => by
    rw [p, ← aux_sym_1716 σ ρ, ← aux_sym_192, p, h2 _ _ (aux_lem_8485 h), eq_of_complex_lem_505]
  choose y hy using fun i => v.fix (Y i) fun ρ h => congrFun (r ρ h) i
  exact ⟨y, fun σ => by rw [show v.κ ∘ y = Y from funext hy, p]⟩
theorem lift (F₀ : AuxStruct297) (A : aux_sym_5908 → Prop) (le : F₀ ≤ F) (i : matrixComplexDef_135 F₀ ε) (a1 : ∀ σ τ, aux_sym_9214 F σ τ → (A σ ↔ A τ))
    (a2 : ∀ σ ρ, v.AuxNs399 ρ → (A (σ.trans ρ) ↔ A σ)) (a3 : ∀ σ, A σ → aux_sym_7508 v F₀ σ) {y₀ : aux_sym_3583 D.n ℂ} (e : ε *ᵥ y₀ = y₀)
    (f : ∀ ρ, v.AuxNs399 ρ → aux_sym_9214 F₀ ρ (.refl ℂ) → ρ ∘ y₀ = y₀) : ∃ y : aux_sym_3583 D₁.n ℚ_[l], ∀ σ : aux_sym_5908,
      (A σ → ∀ ρ, v.AuxNs399 ρ → aux_sym_9214 F₀ σ ρ → b.J'.map σ *ᵥ (v.κ ∘ y) = ρ ∘ y₀) ∧ (¬ A σ → b.J'.map σ *ᵥ (v.κ ∘ y) = 0) := by
  classical
  have : ∀ σ, ∃ z : aux_sym_3583 D.n ℂ, (A σ → ∀ ρ, v.AuxNs399 ρ → aux_sym_9214 F₀ σ ρ → z = ρ ∘ y₀) ∧ (¬ A σ → z = 0) := fun σ => by
    by_cases h : A σ
    · obtain ⟨τ, p, r⟩ := a3 σ h
      refine ⟨τ ∘ y₀, fun _ ρ p' r' => ?_, fun n => absurd h n⟩
      conv_rhs => rw [← f _ (aux_lem_4443 p (aux_lem_8485 p')) (complex_iff_lem_13.2 (aux_lem_31853 (aux_lem_13730 r) r'))]
      exact (eq_of_complex_lem_505 ρ _).symm
    · exact ⟨0, fun n => absurd n h, fun _ => rfl⟩
  choose φ p r using this
  refine Exists.elim (aux_decl_209 b (v := v) φ (fun σ τ g => ?_) (fun σ ρ g => ?_) fun σ => ?_) fun y hy =>
    ⟨y, fun σ => by rw [hy σ]; exact ⟨p σ, r σ⟩⟩
  all_goals by_cases h : A σ
  · obtain ⟨ρ, s, t⟩ := a3 σ h
    rw [p σ h ρ s t, p τ ((a1 σ τ g).1 h) ρ s (aux_lem_31853 (fun z m => (g z (le m)).symm) t)]
  · rw [r σ h, r τ (mt (a1 σ τ g).2 h)]
  · obtain ⟨τ, s, t⟩ := a3 σ h
    rw [p σ h τ s t, p _ ((a2 σ ρ g).2 h) (τ.trans ρ) (aux_lem_4443 s g) fun z m => congrArg ρ (t z m)]; rfl
  · rw [r σ h, r _ (mt (a2 σ ρ g).1 h), aux_decl_40]
  · obtain ⟨ρ, s, t⟩ := a3 σ h
    rw [p σ h ρ s t, eq_of_matrix_complex_lem_172 i t, ← aux_sym_192, e]
  · rw [r σ h, mulVec_zero]
theorem aux_decl_938 {y₀ : aux_sym_3583 D.n ℂ} (e : ε *ᵥ y₀ = y₀) (f : ∀ ρ, v.AuxNs399 ρ → aux_sym_9214 F ρ (.refl ℂ) → ρ ∘ y₀ = y₀) : ∃ y : aux_sym_3583 D₁.n ℚ_[l],
    b.J' *ᵥ (v.κ ∘ y) = y₀ ∧ ∀ σ, ¬ aux_sym_7508 v F σ → b.J'.map σ *ᵥ (v.κ ∘ y) = 0 := by
  obtain ⟨y, h⟩ := lift b F (aux_sym_7508 v F) le_rfl (b.aux_sym_4775.1 ▸ aux_lem_18471 b.rat.2.1 b.rat.1) (fun _ _ => aux_iff_lem_70) (fun _ _ => aux_iff_lem_1746) (fun _ => id) e f
  exact ⟨y, (h _).1 ⟨_, complex_lem_135, aux_lem_13693⟩ _ complex_lem_135 aux_lem_13693, fun σ => (h σ).2⟩
theorem matrix_eq_zero_of_complex_lem {A₀ : Matrix (Fin D.n) a ℂ} (e : ε * A₀ = A₀) (f : matrixComplexDef_135 F A₀) : ∃ A : Matrix (Fin D₁.n) a ℚ_[l],
    b.J' * A.map v.κ = A₀ ∧ ∀ σ, ¬ aux_sym_7508 v F σ → b.J'.map σ * A.map v.κ = 0 := by
  choose y p r using fun j => aux_decl_938 b (v := v) (y₀ := fun i => A₀ i j) (funext fun i => congrFun (congrFun e i) j)
    fun ρ _ g => funext fun i => g _ (f i j)
  exact ⟨of fun i j => y j i, Matrix.ext fun i j => congrFun (p j) i, fun σ n => Matrix.ext fun i j => congrFun (r j σ n) i⟩

def aux_sym_9729 (v : aux_sym_360 l) (e₁ : aux_sym_5046 D₁.n ℚ_[l]) : Prop := b.J' * e₁.map v.κ = b.J' ∧ ∀ σ, ¬ aux_sym_7508 v F σ → b.J'.map σ * e₁.map v.κ = 0
variable {b} {e₁ : aux_sym_5046 D₁.n ℚ_[l]} (t : aux_sym_9729 b v e₁)
include t
theorem aux_sym_9729.on {σ : aux_sym_5908} (h : aux_sym_7508 v F σ) : b.J'.map σ * e₁.map v.κ = b.J'.map σ := by
  obtain ⟨ρ, p, r⟩ := h
  rw [aux_sym_3510 b p r, t.1, eq_of_matrix_complex_lem_172 b.rat.2.1 r]
theorem aux_sym_9729.iff_of_matrix_lem_34 {A : Matrix (Fin D₁.n) a ℚ_[l]} : e₁ * A = A ↔ ∀ σ, ¬ aux_sym_7508 v F σ → b.J'.map σ * A.map v.κ = 0 :=
  ⟨fun h σ n => by rw [← h, aux_decl_370, ← Matrix.mul_assoc, t.2 σ n, Matrix.zero_mul], fun h => aux_sym_5879 v.κ <| eq_of_matrix_complex_lem_149 b fun σ => by
    rw [aux_decl_370, ← Matrix.mul_assoc]
    by_cases n : aux_sym_7508 v F σ
    · rw [t.on n]
    · rw [t.2 σ n, h σ n, Matrix.zero_mul]⟩
theorem aux_sym_9729.aux_iff_lem_1371 {y : aux_sym_3583 D₁.n ℚ_[l]} : e₁ *ᵥ y = y ↔ ∀ σ, ¬ aux_sym_7508 v F σ → b.J'.map σ *ᵥ (v.κ ∘ y) = 0 :=
  ⟨fun h σ n => by rw [← h, aux_sym_192, mulVec_mulVec, t.2 σ n, zero_mulVec], fun h => aux_sym_3596 v.κ <| eq_of_complex_lem_422 b fun σ => by
    rw [aux_sym_192, mulVec_mulVec]
    by_cases n : aux_sym_7508 v F σ
    · rw [t.on n]
    · rw [t.2 σ n, h σ n, zero_mulVec]⟩
theorem aux_sym_9729.eq_of_matrix_lem_587 {A B : Matrix (Fin D₁.n) a ℚ_[l]} (h : b.J' * A.map v.κ = b.J' * B.map v.κ) : e₁ * A = e₁ * B :=
  aux_sym_5879 v.κ <| eq_of_matrix_complex_lem_149 b fun σ => by
    rw [aux_decl_370, aux_decl_370, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    by_cases n : aux_sym_7508 v F σ
    · rw [t.on n]; obtain ⟨ρ, p, r⟩ := n; rw [aux_sym_3510 b p r, aux_sym_3510 b p r, h]
    · rw [t.2 σ n, Matrix.zero_mul, Matrix.zero_mul]
theorem aux_sym_9729.aux_eq_lem_5137 {x y : aux_sym_3583 D₁.n ℚ_[l]} (h : b.J' *ᵥ (v.κ ∘ x) = b.J' *ᵥ (v.κ ∘ y)) : e₁ *ᵥ x = e₁ *ᵥ y := funext fun i =>
  congrFun (congrFun (t.eq_of_matrix_lem_587 (A := of fun i (_ : Unit) => x i) (B := of fun i (_ : Unit) => y i)
    (Matrix.ext fun i _ => congrFun h i)) i) ()
theorem aux_sym_9729.aux_decl_458 (hε : ε ∈ aux_sym_5619 D.L ℂ) : e₁ ∈ aux_sym_5619 D₁.L ℚ_[l] := fun x => aux_sym_5879 v.κ <| eq_of_matrix_complex_lem_149 b fun σ => by
  rw [aux_decl_370, aux_decl_370, aux_decl_282, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hom b hε, Matrix.mul_assoc (ad _ _ _)]
  by_cases n : aux_sym_7508 v F σ
  · rw [t.on n, hom b hε]
  · rw [t.2 σ n, Matrix.zero_mul, Matrix.mul_zero]
theorem aux_sym_9729.cases {y : aux_sym_3583 D₁.n ℚ_[l]} (h : e₁ *ᵥ y = y) (σ : aux_sym_5908) :
    b.J'.map σ *ᵥ (v.κ ∘ y) = 0 ∨ ∃ ρ, v.AuxNs399 ρ ∧ aux_sym_9214 F σ ρ ∧ b.J'.map σ *ᵥ (v.κ ∘ y) = ρ ∘ (b.J' *ᵥ (v.κ ∘ y)) :=
  (em (aux_sym_7508 v F σ)).symm.imp (t.aux_iff_lem_1371.1 h σ) fun ⟨ρ, p, r⟩ => ⟨ρ, p, r, aux_eq_lem_4037 b p r y⟩
end aux_sym_6671.aux_sym_6929.aux_sym_4990
