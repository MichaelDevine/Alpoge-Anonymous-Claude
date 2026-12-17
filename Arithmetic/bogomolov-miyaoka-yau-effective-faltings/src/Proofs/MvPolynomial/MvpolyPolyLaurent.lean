import Proofs.Polynomial.PolyLaurentLinearMapEq

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

variable {g k d : ℕ}

def AuxNs6060 (C : AuxStruct209 ℂ g) (a : Fin k → ℂ) (a' : Fin (k + 1) → ℂ) (u : AuxNs1909 k d) : Prop :=
  ∀ φ f : C.ring, φ.1 = shift C k a → f.1 = shift C (k + 1) a' → AuxNs3650 φ f u

theorem aux_lem_18303 {R : Type} [CommRing R] (C : AuxStruct209 R g) (k : ℕ) : shift C k 0 = C.f k := by
  simp [shift]

theorem iff_of_complex_lem_90 (b : Fin d → ℂ) : (aux_decl_332 b).Separable ↔ (aux_decl_332 b).discr ≠ 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h : aux_decl_332 b = C 1 := by simp [aux_decl_332]
    rw [h, discr_C]
    simp [separable_one]
  · have hm := poly_of_complex_lem_3 b
    have hpos : 0 < (aux_decl_332 b).degree := natDegree_pos_iff_degree_pos.1 (by rw [poly_eq_of_complex_lem_7]; exact hd)
    rw [separable_def, ← isUnit_resultant_iff_isCoprime hm, isUnit_iff_ne_zero, natDegree_derivative,
      resultant_deriv hpos, hm.leadingCoeff]
    simp

theorem AuxNs2638.aux_lem_3381 (cl : AuxNs2638) {R : Type} [CommRing R] {C : AuxStruct209 R g} (hC : C.AuxNs91) (hk : 2 * g ≤ k)
    (a : Fin k → R) : ∃ φ : C.ring, φ.1 = shift C k a ∧ AuxNs2916 k φ.1 := by
  obtain ⟨h₁, h₂⟩ := ((cl g R C hC).2.2.2.1 k hk (shift C k a)).2 ⟨a, rfl⟩
  exact ⟨⟨_, h₁⟩, rfl, h₂⟩

theorem AuxNs3069.aux_lem_3492 (pf : AuxNs3069) {P : Type} {O : Set P} (hO : O.Nonempty) (S : Subalgebra ℂ (P → ℂ))
    (hS : ∀ F ∈ S, ∀ F', EqOn F F' O → F' ∈ S) {G : Finset ℕ} {C : P → AuxStruct209 ℂ g} {a : P → Fin k → ℂ}
    {a' : P → Fin (k + 1) → ℂ} (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k)
    (hC : ∀ p ∈ O, (C p).AuxNs91 ∧ (C p).aux_sym_7455 = G) (hc : ∀ j w, (fun p => (C p).c j w) ∈ S)
    (ha : ∀ j, (fun p => a p j) ∈ S) (ha' : ∀ j, (fun p => a' p j) ∈ S) :
    ∃ u : P → AuxNs1909 k d, (∀ i, (fun p => (u p).1 i) ∈ S) ∧ (∀ i, (fun p => (u p).2 i) ∈ S) ∧
      (fun p => (aux_decl_332 (u p).2).discr) ∈ S ∧ ∀ p ∈ O, AuxNs6060 (C p) (a p) (a' p) (u p) := by
  classical
  obtain ⟨p₀, hp₀⟩ := hO
  obtain ⟨u, h₁, h₂, h₃, h₄⟩ := pf g k d P S G (fun p => if p ∈ O then C p else C p₀) a a' hk hg hd
    (fun p => by
      by_cases hp : p ∈ O
      · simpa [hp] using hC p hp
      · simpa [hp] using hC p₀ hp₀)
    (fun j w => hS _ (hc j w) _ fun p hp => by simp [hp]) ha ha'
  refine ⟨u, h₁, h₂, h₃, fun p hp => ?_⟩
  have h : AuxNs6060 (if p ∈ O then C p else C p₀) (a p) (a' p) (u p) := fun φ f hφ hf => (h₄ p φ f hφ hf _).2 rfl
  simpa only [hp, ↓reduceIte] using h

theorem AuxNs6060.aux_lem_392 (cl : AuxNs2638) (pf : AuxNs3069) {C : AuxStruct209 ℂ g} (hC : C.AuxNs91) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {a : Fin k → ℂ} {a' : Fin (k + 1) → ℂ} {u v : AuxNs1909 k d}
    (hu : AuxNs6060 C a a' u) (aux_sym_6589 : AuxNs6060 C a a' v) : u = v := by
  obtain ⟨φ, hφ, -⟩ := cl.aux_lem_3381 hC hg a
  obtain ⟨f, hf, -⟩ := cl.aux_lem_3381 hC (hg.trans k.le_succ) a'
  obtain ⟨w, -, -, -, hw⟩ := pf g k d Unit ⊤ C.aux_sym_7455 (fun _ => C) (fun _ => a) (fun _ => a') hk hg hd
    (fun _ => ⟨hC, rfl⟩) (fun _ _ => Algebra.mem_top) (fun _ => Algebra.mem_top) fun _ => Algebra.mem_top
  rw [(hw () φ f hφ hf u).1 (hu φ f hφ hf), (hw () φ f hφ hf v).1 (aux_sym_6589 φ f hφ hf)]

def mvpolyAlgHomComplexDef_8 (k : ℕ) : MvPolynomial (Fin k) ℂ →ₐ[ℂ] (Fin k → ℂ) → ℂ :=
  AlgHom.pi fun a => MvPolynomial.aeval a

theorem AuxNs6060.eq_of_complex_lem_2 (cl : AuxNs2638) (pf : AuxNs3069) {C : AuxStruct209 ℂ g} (hC : C.AuxNs91) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {a : Fin k → ℂ} {a' a'' : Fin (k + 1) → ℂ} {u v : AuxNs1909 k d}
    (hu : AuxNs6060 C a a' u) (aux_sym_6589 : AuxNs6060 C a a'' v) : u.2 = v.2 := by
  obtain ⟨f, hf, -⟩ := cl.aux_lem_3381 hC (hg.trans k.le_succ) a'
  have h : AuxNs6060 C a a'' (v.1, u.2) := fun φ f' hφ hf' =>
    have h := aux_sym_6589 φ f' hφ hf'
    ⟨h.1, h.2.1, h.2.2.1, (hu φ f hφ hf).2.2.2⟩
  exact (Prod.ext_iff.1 (h.aux_lem_392 cl pf hC hk hg hd aux_sym_6589)).2

theorem complex_eval_iff_lem_2 (cl : AuxNs2638) (pf : AuxNs3069) {C : AuxStruct209 ℂ g} (hC : C.AuxNs91) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) : ∃ Q : MvPolynomial (Fin k) ℂ, ∀ (a : Fin k → ℂ) (a' : Fin (k + 1) → ℂ)
      (u : AuxNs1909 k d), AuxNs6060 C a a' u → ((aux_decl_332 u.2).Separable ↔ MvPolynomial.eval a Q ≠ 0) := by
  have hconst : ∀ c : ℂ, (fun _ => c) ∈ (mvpolyAlgHomComplexDef_8 k).range := fun c =>
    (mvpolyAlgHomComplexDef_8 k).range.algebraMap_mem c
  have hX : ∀ j, (fun p : Fin k → ℂ => p j) ∈ (mvpolyAlgHomComplexDef_8 k).range := fun j =>
    (AlgHom.mem_range _).2 ⟨MvPolynomial.X j, funext fun p => MvPolynomial.aeval_X p j⟩
  obtain ⟨w, -, -, hQ, hw⟩ := pf.aux_lem_3492 (O := univ) ⟨0, trivial⟩ (mvpolyAlgHomComplexDef_8 k).range
    (fun F hF F' h => (eqOn_univ _ _).1 h ▸ hF) (G := C.aux_sym_7455)
    (C := fun _ => C) (a := fun p => p) (a' := fun _ => 0) hk hg hd (fun _ _ => ⟨hC, rfl⟩)
    (fun j w => hconst (C.c j w)) hX fun _ => hconst 0
  obtain ⟨Q, hQ⟩ := (AlgHom.mem_range _).1 hQ
  refine ⟨Q, fun a a' u hu => ?_⟩
  have h : MvPolynomial.aeval a Q = (aux_decl_332 (w a).2).discr := congrFun hQ a
  rw [hu.eq_of_complex_lem_2 cl pf hC hk hg hd (hw a trivial), iff_of_complex_lem_90, ← h, MvPolynomial.aeval_eq_eval]

theorem AuxNs6060.iff_of_complex_lem (cl : AuxNs2638) (aux_sym_8265 : laurentSubalgebraComplexDef_3) (nm : laurentSubalgebraComplexDef_2) {C : AuxStruct209 ℂ g} (hC : C.AuxNs91)
    (hk : 0 < k) (hg : 2 * g ≤ k) {a : Fin k → ℂ} {a' : Fin (k + 1) → ℂ} {u : AuxNs1909 k d} (hu : AuxNs6060 C a a' u) :
    u.AuxNs285 ↔ IsIntegrallyClosed C.ring := by
  obtain ⟨φ, hφ, -⟩ := cl.aux_lem_3381 hC hg a
  obtain ⟨f, hf, -⟩ := cl.aux_lem_3381 hC (hg.trans k.le_succ) a'
  exact (nm C.ring g k d φ f u (aux_sym_8265.1 g C hC) hk (hu φ f hφ hf)).1

end aux_sym_5167.aux_sym_7962.AuxNs5282
