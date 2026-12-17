import Proofs.MvPolynomial.MvpolyMatrixComplex74
import Proofs.MvPolynomial.MvpolyMatrixDet225
import Proofs.Matrix.MatrixDetComplexEq28

set_option autoImplicit false
noncomputable section
namespace AuxNs893.C.AuxNs6113
open aux_sym_9078 aux_sym_3620 aux_sym_3620.P Matrix Complex Filter Topology Finset
open aux_sym_9078.aux_sym_5475 (complexDef_360 aux_sym_6959 sym aux_sym_1184 aux_sym_7103)
variable {g M : ℕ}

def aux_sym_255 (ν : (aux_sym_2711 g → ℂ) → complexDef_360 g → ℂ) (F : aux_sym_2711 g → ℂ) (p : complexDef_360 g × aux_sym_2711 g) : ℂ := ν (fun u => F u * aux_sym_3994 p.2 u) p.1
def aux_sym_9936 (ν : (aux_sym_2711 g → ℂ) → complexDef_360 g → ℂ) : Prop := ∀ F (p : complexDef_360 g × aux_sym_2711 g), AuxNs790 F → p.1 ∈ aux_sym_7103 g → AnalyticAt ℂ (aux_sym_255 ν F) p ∧
  ∀ ξ, fderiv ℂ (aux_sym_255 ν F) p ξ = ∑ q : Fin g × Fin g, Real.pi * I * sym ξ.1 q.1 q.2 * aux_sym_255 ν (fun u => F u * u q.1 * u q.2) p +
    ∑ k, ξ.2 k * aux_sym_255 ν (fun u => F u * u k) p
def aux_decl_63 (g : ℕ) : complexDef_360 g × aux_sym_2711 g →L[ℂ] complexDef_360 g × aux_sym_2711 g := (ContinuousLinearMap.fst ℂ _ _).prod 0
def aux_sym_4354 (i j : Option (Fin g)) (u : aux_sym_2711 g) : ℂ := aux_sym_6281 i u * aux_sym_6281 j u
def aux_sym_225 (M : ℕ) (ν : (aux_sym_2711 g → ℂ) → complexDef_360 g → ℂ) (F : aux_sym_2711 g → ℂ) (p : complexDef_360 g × aux_sym_2711 g) : ℂ := aux_sym_255 ν F p / aux_sym_8380 M p.1
def den (M : ℕ) : (Option (Fin g) × Option (Fin g)) × aux_sym_6119 g M ⊕ Bool → complexDef_360 g × aux_sym_2711 g → ℂ
  | .inl k => fun p => aux_sym_225 M (aux_sym_4578 M (aux_sym_2758 k.1.1 + aux_sym_2758 k.1.2) fun i => k.2 i) (aux_sym_4354 none none) (aux_decl_63 g p)
  | .inr false => fun p => (of fun i j => aux_sym_225 M (aux_sym_4578 M (aux_sym_2758 (some i)) 0) (aux_sym_4354 (some j) none) (aux_decl_63 g p)).det
  | .inr true => aux_sym_225 M (aux_sym_4578 M 0 0) (aux_sym_4354 none none)
def aux_sym_4746 (g M : ℕ) : Set (complexDef_360 g × aux_sym_2711 g → ℂ) :=
  {f | (∃ c i j, f = fun p => aux_sym_225 M (aux_sym_3296 M c) (aux_sym_4354 i j) (aux_decl_63 g p)) ∨ ∃ c i, f = aux_sym_225 M (aux_sym_3296 M c) (aux_sym_4354 i none)}
def aux_sym_10825 (g M : ℕ) : Set (complexDef_360 g × aux_sym_2711 g → ℂ) := aux_sym_4746 g M ∪ Set.range fun a p => (den M a p)⁻¹

theorem aux_sym_2156 : aux_sym_4354 (g := g) none none = 1 := funext fun _ => one_mul _
theorem aux_sym_3508 (j : Fin g) : aux_sym_4354 (some j) none = fun u => u j := funext fun _ => mul_one _
theorem aux_eq_lem_2532 (a : aux_sym_5412 g M) (p : complexDef_360 g × aux_sym_2711 g) : aux_sym_1403 M a p = aux_sym_225 M (aux_sym_3296 M a.1) (aux_sym_4354 a.2.1 a.2.2) p := by
  unfold aux_sym_1403 aux_sym_225 aux_sym_255 aux_sym_4354; rfl
theorem of_complex_lem_126 (ν : (aux_sym_2711 g → ℂ) → complexDef_360 g → ℂ) (F : aux_sym_2711 g → ℂ) (p : complexDef_360 g × aux_sym_2711 g) : aux_sym_255 ν F (aux_decl_63 g p) = ν F p.1 :=
  congrArg (ν · p.1) (funext fun u => by simp [aux_sym_3994, aux_decl_63])
theorem aux_lem_20005 (ν : (aux_sym_2711 g → ℂ) → complexDef_360 g → ℂ) (F : aux_sym_2711 g → ℂ) (p : complexDef_360 g × aux_sym_2711 g) : aux_sym_225 M ν F (aux_decl_63 g p) = ν F p.1 / aux_sym_8380 M p.1 := by
  rw [aux_sym_225, of_complex_lem_126]; rfl
theorem aux_sym_669 (ν : (aux_sym_2711 g → ℂ) → complexDef_360 g → ℂ) (p : complexDef_360 g × aux_sym_2711 g) : aux_sym_255 ν (aux_sym_4354 none none) p = ν (aux_sym_3994 p.2) p.1 :=
  congrArg (ν · p.1) (funext fun u => by simp [aux_sym_2156])
theorem aux_eq_lem_14612 {ν : (aux_sym_2711 g → ℂ) → complexDef_360 g → ℂ} {F F' : aux_sym_2711 g → ℂ} (h : ∀ u, F u = F' u) (p : complexDef_360 g × aux_sym_2711 g) :
    aux_sym_225 M ν F p = aux_sym_225 M ν F' p := by rw [funext h]
theorem aux_decl_148 (aux_sym_4847 : auxDef_13114) (hM : aux_sym_5128 g M) {v : complexDef_360 g} (aux_sym_6589 : v ∈ aux_sym_6687 g) : aux_sym_8380 M v ≠ 0 := aux_ne_zero_lem_332 aux_sym_4847 hM aux_sym_6589 0
theorem aux_eq_lem_5260 (p : complexDef_360 g × aux_sym_2711 g) : aux_sym_8380 M p.1 = aux_sym_255 (aux_sym_4578 M 0 0) 1 (aux_decl_63 g p) := (of_complex_lem_126 (aux_sym_4578 M 0 0) 1 p).symm
theorem aux_sym_5927 (i j : Fin g) : sym (0 : complexDef_360 g) i j = 0 := by simp [sym]

section
variable (aux_sym_7527 : convexComplexExpDef)
include aux_sym_7527

theorem of_option_lem_39 (i : Option (Fin g)) : AuxNs790 (aux_sym_6281 i) := by
  cases i
  exacts [complex_lem_246 aux_sym_7527, aux_lem_2488 aux_sym_7527 _]

theorem aux_lem_12985 (aux_sym_5636 : AuxNs1463) {Λ : ℕ} (hΛ : 0 < Λ) (a b : Fin g → ℝ) : aux_sym_9936 (aux_sym_10448 Λ a b) := fun F p hF hp => by
  have f : AuxNs1027 (aux_sym_10448 Λ a b) := (aux_sym_7527 g).2.2.2.2.2.2.1 _ _ _ hΛ
  have t1 := fun k => aux_lem_23421 aux_sym_7527 (aux_lem_23421 aux_sym_7527 hF (aux_lem_2488 aux_sym_7527 k)) (aux_lem_20040 aux_sym_7527 p.2)
  have t2 := fun q : Fin g × Fin g => aux_lem_23421 aux_sym_7527 (aux_lem_23421 aux_sym_7527 (aux_lem_23421 aux_sym_7527 hF (aux_lem_2488 aux_sym_7527 q.1)) (aux_lem_2488 aux_sym_7527 q.2)) (aux_lem_20040 aux_sym_7527 p.2)
  refine ⟨(aux_sym_5636 g Λ a b F p hΛ hF hp).1, fun ξ => ((aux_sym_5636 g Λ a b F p hΛ hF hp).2 ξ).trans ?_⟩
  simp only [aux_sym_255]
  rw [← f.aux_sym_39 aux_sym_7527 hp _ _ t1, ← f.aux_sym_39 aux_sym_7527 hp _ _ t2, ← f.add' hp (sum_mem_of_complex_finset_lem_16 aux_sym_7527 _ fun q => aux_lem_23421 aux_sym_7527 (of_complex_lem_737 aux_sym_7527 _) (t2 q))
    (sum_mem_of_complex_finset_lem_16 aux_sym_7527 _ fun q => aux_lem_23421 aux_sym_7527 (of_complex_lem_737 aux_sym_7527 _) (t1 q))]
  refine congrArg (aux_sym_10448 Λ a b · p.1) (funext fun u => ?_)
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, mul_sum, sum_mul, add_mul]
  exact congrArg₂ _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring) (sum_congr rfl fun _ _ => by ring)

theorem aux_lem_14333 (aux_sym_5636 : AuxNs1463) (c : aux_sym_6119 g M) : aux_sym_9936 (aux_sym_3296 M c) := fun F p hF hp => by
  obtain ⟨a, b⟩ := aux_lem_12985 aux_sym_7527 aux_sym_5636 one_pos (fun j => -((c (.inr j) : ℕ) : ℝ) / M) (fun j => ((c (.inl j) : ℕ) : ℝ) / M) F p hF hp
  refine ⟨analyticAt_const.mul a, fun ξ => (DFunLike.congr_fun (fderiv_const_mul a.differentiableAt _) ξ).trans ?_⟩
  rw [ContinuousLinearMap.smul_apply, b, smul_eq_mul, mul_add, mul_sum, mul_sum]
  exact congrArg₂ _ (sum_congr rfl fun _ _ => mul_left_comm _ _ _) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem complex_deriv_eq_lem_32 {ν : (aux_sym_2711 g → ℂ) → complexDef_360 g → ℂ} (h : aux_sym_9936 ν) {F : aux_sym_2711 g → ℂ} (hF : AuxNs790 F) {p : complexDef_360 g × aux_sym_2711 g} (hp : p.1 ∈ aux_sym_6687 g) (k : Fin g)
    (ε : ℂ) : fderiv ℂ (aux_sym_255 ν F) p (0, ε • Pi.single k 1) = ε * aux_sym_255 ν (fun u => F u * u k) p := by
  rw [(h F p hF (aux_mem_lem_1557 aux_sym_7527 hp)).2]
  simp [aux_sym_5927, Pi.single_apply]

theorem aux_lem_6751 (aux_sym_5636 : AuxNs1463) (hM : aux_sym_5128 g M) : aux_sym_9936 (aux_sym_4578 (g := g) M 0 0) :=
  aux_lem_12985 aux_sym_7527 aux_sym_5636 (by have := Nat.le_of_dvd hM.aux_sym_233 hM.2; omega) _ _

theorem aux_decl_177 (i j : Option (Fin g)) : AuxNs790 (aux_sym_4354 i j) := aux_lem_23421 aux_sym_7527 (of_option_lem_39 aux_sym_7527 i) (of_option_lem_39 aux_sym_7527 j)

attribute [local irreducible] aux_sym_10448 aux_sym_3296 aux_sym_4578 P.aux_sym_8380

theorem aux_sym_3864 {ν : (aux_sym_2711 g → ℂ) → complexDef_360 g → ℂ} (h : aux_sym_9936 ν) {v : complexDef_360 g} (aux_sym_6589 : v ∈ aux_sym_6687 g) : AuxNs536 fun i j t => aux_sym_255 ν (aux_sym_4354 i j) (v, t) := by
  refine ⟨fun i => by simp only [show aux_sym_4354 none i = aux_sym_4354 i none from funext fun _ => mul_comm _ _], fun i j t ε => ?_⟩
  have aux_sym_410 := aux_decl_177 aux_sym_7527 i none
  refine ((h _ (v, t) aux_sym_410 (aux_mem_lem_1557 aux_sym_7527 aux_sym_6589)).1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const 0 v).prodMk
    ((((hasDerivAt_id' (0 : ℂ)).const_mul ε).smul_const (Pi.single j 1 : aux_sym_2711 g)).const_add t)) (by simp)).congr_deriv ?_
  rw [mul_one, complex_deriv_eq_lem_32 aux_sym_7527 h aux_sym_410 aux_sym_6589, show (fun u => aux_sym_4354 i none u * u j) = aux_sym_4354 i (some j) from funext fun u => by simp [aux_sym_4354, aux_sym_6281]]

variable {G : Set (complexDef_360 g × aux_sym_2711 g → ℂ)} {b : ℕ}

theorem aux_sym_10135 {ν : (aux_sym_2711 g → ℂ) → complexDef_360 g → ℂ} (h : aux_sym_9936 ν) {F : aux_sym_2711 g → ℂ} (hF : AuxNs790 F) (π : complexDef_360 g × aux_sym_2711 g → complexDef_360 g × aux_sym_2711 g)
    (hπ : ∀ p, (π p).1 = p.1) (η : complexDef_360 g × aux_sym_2711 g) (h1 : ∀ k, Q (aux_sym_5860 g M) G b fun p => aux_sym_225 M ν (fun u => F u * u k) (π p))
    (h2 : η.1 = 0 ∨ ∀ k l, Q (aux_sym_5860 g M) G b fun p => aux_sym_225 M ν (fun u => F u * u k * u l) (π p)) :
    Q (aux_sym_5860 g M) G b fun p => fderiv ℂ (aux_sym_255 ν F) (π p) η / aux_sym_8380 M p.1 := by
  refine ((Q.aux_sym_39 univ (F := fun (q : Fin g × Fin g) p => Real.pi * I * sym η.1 q.1 q.2 *
    aux_sym_225 M ν (fun u => F u * u q.1 * u q.2) (π p)) fun q _ => ?_).add
      (Q.aux_sym_39 univ fun k _ => (h1 k).aux_sym_828 (η.2 k))).congr fun p hp => ?_
  · exact h2.elim (fun e => (Q.c b 0).congr fun _ _ => by rw [e, aux_sym_5927, mul_zero, zero_mul]) fun h => (h _ _).aux_sym_828 _
  · rw [(h F _ hF (aux_mem_lem_1557 aux_sym_7527 (hπ p ▸ hp.1))).2]
    simp only [add_div, sum_div, mul_div_assoc, aux_sym_225, hπ]

variable (aux_sym_1193 : auxDef_3595) (aux_sym_4847 : auxDef_13114) (hM : aux_sym_5128 g M)
include hM

include aux_sym_4847 in
theorem complex_analytic_lem_129 (aux_sym_5636 : AuxNs1463) {ν : (aux_sym_2711 g → ℂ) → complexDef_360 g → ℂ} (h : aux_sym_9936 ν) {F : aux_sym_2711 g → ℂ} (hF : AuxNs790 F) (π : complexDef_360 g × aux_sym_2711 g →L[ℂ] complexDef_360 g × aux_sym_2711 g)
    (hπ : ∀ p, (π p).1 = p.1) {p : complexDef_360 g × aux_sym_2711 g} (hp : p ∈ aux_sym_5860 g M) :
    AnalyticAt ℂ (fun p => aux_sym_225 M ν F (π p)) p ∧ ∀ ξ, fderiv ℂ (fun p => aux_sym_225 M ν F (π p)) p ξ =
      fderiv ℂ (aux_sym_255 ν F) (π p) (π ξ) / aux_sym_8380 M p.1 -
        aux_sym_225 M ν F (π p) * (fderiv ℂ (aux_sym_255 (aux_sym_4578 M 0 0) 1) (aux_decl_63 g p) (aux_decl_63 g ξ) / aux_sym_8380 M p.1) := by
  have a1 := (h F (π p) hF (aux_mem_lem_1557 aux_sym_7527 (hπ p ▸ hp.1))).1
  have a2 := (aux_lem_6751 aux_sym_7527 aux_sym_5636 hM 1 (aux_decl_63 g p) (complex_lem_246 aux_sym_7527) (aux_mem_lem_1557 aux_sym_7527 hp.1)).1
  have n : aux_sym_255 (aux_sym_4578 M 0 0) 1 (aux_decl_63 g p) ≠ 0 := aux_eq_lem_5260 (M := M) p ▸ aux_decl_148 aux_sym_4847 hM hp.1
  simp only [aux_sym_225, hπ]
  simp only [aux_eq_lem_5260]
  refine ⟨(a1.comp (π.analyticAt p)).div (a2.comp ((aux_decl_63 g).analyticAt p)) n, fun ξ => ?_⟩
  simp only [div_eq_mul_inv]
  rw [HasFDerivAt.fderiv (f := fun p => aux_sym_255 ν F (π p) * (aux_sym_255 (aux_sym_4578 M 0 0) 1 (aux_decl_63 g p))⁻¹)
    ((a1.differentiableAt.hasFDerivAt.comp p π.hasFDerivAt).mul ((hasDerivAt_inv n).comp_hasFDerivAt p
      (a2.differentiableAt.hasFDerivAt.comp p (aux_decl_63 g).hasFDerivAt)))]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    Function.comp]
  ring

omit aux_sym_7527 in
include aux_sym_4847 in
theorem aux_lem_137 {p : complexDef_360 g × aux_sym_2711 g} (aux_sym_6589 : p.1 ∈ aux_sym_6687 g) : (∀ i, aux_sym_225 M (aux_sym_4578 M (aux_sym_2758 (some i)) 0) (aux_sym_4354 none none) (aux_decl_63 g p) ≠ 0) ∧
    den M (.inr false) p = (∏ i, aux_sym_225 M (aux_sym_4578 M (aux_sym_2758 (some i)) 0) (aux_sym_4354 none none) (aux_decl_63 g p)) * (aux_sym_5487 M p.1).det := by
  have n : ∀ i, aux_sym_4578 M (aux_sym_2758 (some i)) 0 1 p.1 ≠ 0 := fun i => by simpa [aux_sym_2758] using ((aux_sym_4847 g M hM).2.2 _ aux_sym_6589).1 (some i) none 0
  simp only [den, aux_lem_20005, aux_sym_2156, aux_sym_3508]
  refine ⟨fun i => div_ne_zero (n i) (aux_decl_148 aux_sym_4847 hM aux_sym_6589), ?_⟩
  rw [← det_diagonal, ← det_mul]
  refine congrArg det (Matrix.ext fun i j => ?_)
  rw [diagonal_mul, aux_sym_5487, of_apply, of_apply, mul_comm, div_mul_div_cancel₀ (n i)]

omit aux_sym_7527 in
include aux_sym_4847 in
theorem aux_sym_3930 (a) {p : complexDef_360 g × aux_sym_2711 g} (hp : p ∈ aux_sym_5860 g M) : den M a p ≠ 0 := by
  have k := (aux_sym_4847 g M hM).2.2 _ hp.1
  rcases a with k' | _ | _
  · simp only [den, aux_lem_20005, aux_sym_2156]
    exact div_ne_zero (k.1 _ _ _) (aux_decl_148 aux_sym_4847 hM hp.1)
  · rw [(aux_lem_137 aux_sym_4847 hM hp.1).2]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun i _ => (aux_lem_137 aux_sym_4847 hM hp.1).1 i) k.2.1
  · simp only [den, aux_sym_225, aux_sym_669]
    exact div_ne_zero hp.2 (aux_decl_148 aux_sym_4847 hM hp.1)

theorem aux_lem_17996 (aux_sym_5636 : AuxNs1463) : IsOpen (aux_sym_5860 g M) :=
  isOpen_iff_mem_nhds.2 fun p hp => inter_mem (((aux_sym_7527 g).2.2.2.2.1.preimage continuous_fst).mem_nhds hp.1)
    (((aux_lem_6751 aux_sym_7527 aux_sym_5636 hM _ p (aux_decl_177 aux_sym_7527 none none) (aux_mem_lem_1557 aux_sym_7527 hp.1)).1.continuousAt.eventually_ne
      ((aux_sym_669 (aux_sym_4578 M 0 0) p).trans_ne hp.2)).mono fun q h => (aux_sym_669 (aux_sym_4578 M 0 0) q).symm.trans_ne h)

include aux_sym_1193
theorem complex_sum_eq_lem_71 (k : Fin g → ℤ) (c : aux_sym_6975 g → ℕ) : ∃ z : aux_sym_6119 g M → ℂ, ∀ F, AuxNs790 F → ∀ p : complexDef_360 g × aux_sym_2711 g, p.1 ∈ aux_sym_6687 g →
    aux_sym_225 M (aux_sym_4578 M k c) F p = ∑ d, z d * aux_sym_225 M (aux_sym_3296 M d) F p := by
  obtain ⟨z, -, hz⟩ := aux_sym_1193 g M k c hM.aux_sym_233 hM.aux_sym_105
  refine ⟨z, fun F hF p hp => ?_⟩
  simp only [aux_sym_225, aux_sym_255, hz _ (aux_lem_23421 aux_sym_7527 hF (aux_lem_20040 aux_sym_7527 p.2)) _ (aux_mem_lem_1557 aux_sym_7527 hp), sum_div, mul_div_assoc]

theorem of_complex_lem_538 (k : Fin g → ℤ) (c : aux_sym_6975 g → ℕ) {F : aux_sym_2711 g → ℂ} (hF : AuxNs790 F) (π : complexDef_360 g × aux_sym_2711 g → complexDef_360 g × aux_sym_2711 g)
    (hπ : ∀ p, (π p).1 = p.1) (h : ∀ d, Q (aux_sym_5860 g M) G b fun p => aux_sym_225 M (aux_sym_3296 M d) F (π p)) :
    Q (aux_sym_5860 g M) G b fun p => aux_sym_225 M (aux_sym_4578 M k c) F (π p) := by
  obtain ⟨z, hz⟩ := complex_sum_eq_lem_71 aux_sym_7527 aux_sym_1193 hM k c
  exact (Q.aux_sym_39 univ fun d _ => (h d).aux_sym_828 (z d)).congr fun p hp => hz F hF _ (hπ p ▸ hp.1)

theorem of_option_lem_46 (k : Fin g → ℤ) (c : aux_sym_6975 g → ℕ) (i j : Option (Fin g)) :
    Q (aux_sym_5860 g M) (aux_sym_4746 g M) 1 fun p => aux_sym_225 M (aux_sym_4578 M k c) (aux_sym_4354 i j) (aux_decl_63 g p) :=
  of_complex_lem_538 aux_sym_7527 aux_sym_1193 hM k c (aux_decl_177 aux_sym_7527 i j) (aux_decl_63 g) (fun _ => rfl) fun d => .gen (.inl ⟨d, i, j, rfl⟩)

theorem of_option_lem (i : Option (Fin g)) : Q (aux_sym_5860 g M) (aux_sym_4746 g M) 1 (aux_sym_225 M (aux_sym_4578 M 0 0) (aux_sym_4354 i none)) :=
  of_complex_lem_538 aux_sym_7527 aux_sym_1193 hM 0 0 (aux_decl_177 aux_sym_7527 i none) (fun p => p) (fun _ => rfl) fun d => .gen (.inr ⟨d, i, rfl⟩)

attribute [local irreducible] aux_sym_225

theorem aux_lem_33112 (a) : Q (aux_sym_5860 g M) (aux_sym_4746 g M) (g + 1) (den M a) := by
  rcases a with k | _ | _
  · exact (of_option_lem_46 aux_sym_7527 aux_sym_1193 hM _ _ none none).mono (by omega)
  · exact (Q.det (d := 1) (A := fun p => of fun i j => aux_sym_225 M (aux_sym_4578 M (aux_sym_2758 (some i)) 0) (aux_sym_4354 (some j) none) (aux_decl_63 g p)) fun i j =>
      of_option_lem_46 aux_sym_7527 aux_sym_1193 hM _ _ (some j) none).mono (by rw [Fintype.card_fin]; omega)
  · exact (of_option_lem aux_sym_7527 aux_sym_1193 hM none).mono (by omega)

include aux_sym_4847
theorem aux_lem_2383 (a) : Q (aux_sym_5860 g M) (aux_sym_10825 g M) (6 * g + 3) fun p => aux_sym_10248 M a p.1 := by
  have up : ∀ {d f}, Q (aux_sym_5860 g M) (aux_sym_4746 g M) d f → Q (aux_sym_5860 g M) (aux_sym_10825 g M) d f := Q.le Set.subset_union_left
  have aux_sym_1850 : ∀ a, Q (aux_sym_5860 g M) (aux_sym_10825 g M) 1 fun p => (den M a p)⁻¹ := fun a => .gen (.inr ⟨a, rfl⟩)
  have a0 : ∀ c i, Q (aux_sym_5860 g M) (aux_sym_10825 g M) 1 fun p => aux_sym_225 M (aux_sym_3296 M c) (aux_sym_4354 i none) (aux_decl_63 g p) := fun c i => up (.gen (.inl ⟨c, i, _, rfl⟩))
  have B : ∀ i j, Q (aux_sym_5860 g M) (aux_sym_10825 g M) 2 fun p => aux_sym_5487 M p.1 i j := fun i j =>
    ((up (of_option_lem_46 aux_sym_7527 aux_sym_1193 hM (aux_sym_2758 (some i)) 0 (some j) none)).mul
      (aux_sym_1850 (.inl ((some i, none), fun _ => ⟨0, hM.aux_sym_233⟩)))).congr fun p hp => by
        show _ = _ * (aux_sym_225 M (aux_sym_4578 M (aux_sym_2758 (some i) + 0) 0) _ _)⁻¹
        rw [add_zero, aux_lem_20005, aux_lem_20005, aux_sym_2156, aux_sym_3508, ← div_eq_mul_inv, div_div_div_cancel_right₀ (aux_decl_148 aux_sym_4847 hM hp.1), aux_sym_5487, of_apply]
  have D : ∀ i j, Q (aux_sym_5860 g M) (aux_sym_10825 g M) (Fintype.card (Fin g) * 2) fun p => ((aux_sym_5487 M p.1).updateRow j (Pi.single i 1)).det :=
    fun i j => Q.det fun k l => by
      simp only [updateRow_apply]; split_ifs
      exacts [Q.c _ _, B k l]
  have A : ∀ i j, Q (aux_sym_5860 g M) (aux_sym_10825 g M) (3 * g + 1) fun p => (aux_sym_5487 M p.1)⁻¹ i j := fun i j =>
    ((((aux_sym_1850 (.inr false)).mul (Q.aux_decl_100 univ (k := fun _ => 1) fun i => up (of_option_lem_46 aux_sym_7527 aux_sym_1193 hM (aux_sym_2758 (some i)) 0 none none))).mul
      (D i j)).mono (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; omega)).congr fun p hp => by
      rw [aux_lem_13348, (aux_lem_137 aux_sym_4847 hM hp.1).2, mul_inv, mul_right_comm _⁻¹,
        inv_mul_cancel₀ (prod_ne_zero_iff.2 fun i _ => (aux_lem_137 aux_sym_4847 hM hp.1).1 i), one_mul]
  rcases a with (c | ⟨c, i⟩ | k) | k | k <;> simp only [aux_sym_10248, aux_sym_4184, Sum.elim_inl, Sum.elim_inr]
  · exact ((a0 c none).mono (by omega)).congr fun p _ => by rw [aux_lem_20005, aux_sym_2156]
  · refine ((Q.aux_sym_39 univ fun j _ => (A j i).mul (a0 c (some j))).mono (by omega)).congr fun p hp => ?_
    simp only [aux_lem_20005, aux_sym_3508, ← mul_div_assoc, ← sum_div]
    rw [← (aux_lem_10128 aux_sym_7527 M c).aux_sym_39 aux_sym_7527 (aux_mem_lem_1557 aux_sym_7527 hp.1) _ _ (aux_lem_2488 aux_sym_7527)]
    exact congrArg (aux_sym_3296 M c · p.1 / _) (funext fun u => by simp [aux_sym_10534, vecMul, dotProduct, mul_comm])
  · exact ((aux_sym_1850 (.inl k)).mono (by omega)).congr fun p _ => by simp only [den, aux_lem_20005, aux_sym_2156, inv_div]
  · exact (B _ _).mono (by omega)
  · refine ((Q.aux_sym_39 univ fun l _ => (Q.aux_sym_39 univ fun m _ => (A m k.1).mul
      (up (of_option_lem_46 aux_sym_7527 aux_sym_1193 hM 0 0 (some m) (some l)))).mul (A l k.2)).mono (by omega)).congr fun p _ => ?_
    simp only [aux_sym_260, aux_decl_370, Matrix.mul_apply, transpose_apply, of_apply, aux_lem_20005]
    rfl

theorem aux_lem_27222 (aux_sym_8610 : complexSumDef_34) (aux_sym_5636 : AuxNs1463) (c i j) : Q (aux_sym_5860 g M) (aux_sym_10825 g M) 8 (aux_sym_225 M (aux_sym_3296 M c) (aux_sym_4354 i j)) := by
  have up : ∀ {d f}, Q (aux_sym_5860 g M) (aux_sym_4746 g M) d f → Q (aux_sym_5860 g M) (aux_sym_10825 g M) d f := Q.le Set.subset_union_left
  have aux_sym_1850 : ∀ a, Q (aux_sym_5860 g M) (aux_sym_10825 g M) 1 fun p => (den M a p)⁻¹ := fun a => .gen (.inr ⟨a, rfl⟩)
  have a1 : ∀ c i, Q (aux_sym_5860 g M) (aux_sym_10825 g M) 1 (aux_sym_225 M (aux_sym_3296 M c) (aux_sym_4354 i none)) := fun c i => up (.gen (.inr ⟨c, i, rfl⟩))
  have a0 : ∀ c i j, Q (aux_sym_5860 g M) (aux_sym_10825 g M) 1 fun p => aux_sym_225 M (aux_sym_3296 M c) (aux_sym_4354 i j) (aux_decl_63 g p) :=
    fun c i j => up (.gen (.inl ⟨c, i, j, rfl⟩))
  rcases j with _ | j
  · exact (a1 c i).mono (by omega)
  rcases i with _ | i
  · exact ((a1 c j).mono (by omega)).congr fun p _ => aux_eq_lem_14612 (fun _ => mul_comm _ _) p
  have aux_sym_8407 := fun k => up (of_option_lem aux_sym_7527 aux_sym_1193 hM k)
  have H : ∀ c, Q (aux_sym_5860 g M) (aux_sym_10825 g M) 5 fun p => aux_sym_225 M (aux_sym_3296 M c) (aux_sym_4354 i j) p * aux_sym_225 M (aux_sym_4578 M 0 0) (aux_sym_4354 none none) p -
      aux_sym_225 M (aux_sym_3296 M c) (aux_sym_4354 i none) p * aux_sym_225 M (aux_sym_4578 M 0 0) (aux_sym_4354 j none) p - aux_sym_225 M (aux_sym_3296 M c) (aux_sym_4354 j none) p * aux_sym_225 M (aux_sym_4578 M 0 0) (aux_sym_4354 i none) p +
      aux_sym_225 M (aux_sym_3296 M c) (aux_sym_4354 none none) p * aux_sym_225 M (aux_sym_4578 M 0 0) (aux_sym_4354 i j) p := fun c => by
    obtain ⟨z, hz⟩ := aux_decl_324 aux_sym_7527 aux_sym_1193 aux_sym_8610 hM c
    refine ((aux_sym_1850 (.inl ((none, none), c))).mul (Q.aux_sym_39 univ fun d _ => (((a1 (d.2 0) none).mul (a1 (d.2 1) none)).aux_sym_828 (z d)).mul
      (((((a0 (d.2 2) i j).mul (a0 (d.2 3) none none)).add ((a0 (d.2 2) i none).mul (a0 (d.2 3) j none))).add
        ((a0 (d.2 2) j none).mul (a0 (d.2 3) i none))).add ((a0 (d.2 2) none none).mul (a0 (d.2 3) i j))))).congr fun p hp => ?_
    have := sum_of_complex_option_lem (aux_sym_3864 aux_sym_7527 (aux_lem_14333 aux_sym_7527 aux_sym_5636 c) hp.1) (aux_sym_3864 aux_sym_7527 (aux_lem_6751 aux_sym_7527 aux_sym_5636 hM) hp.1)
      (fun d : (aux_sym_6119 g M × aux_sym_6119 g M × aux_sym_6119 g M) × (Fin 4 → aux_sym_6119 g M) => aux_sym_3864 aux_sym_7527 (aux_lem_14333 aux_sym_7527 aux_sym_5636 (d.2 2)) hp.1)
      (fun d => aux_sym_3864 aux_sym_7527 (aux_lem_14333 aux_sym_7527 aux_sym_5636 (d.2 3)) hp.1)
      (z := fun d => z d * (aux_sym_255 (aux_sym_3296 M (d.2 0)) (aux_sym_4354 none none) p * aux_sym_255 (aux_sym_3296 M (d.2 1)) (aux_sym_4354 none none) p))
      (K := aux_sym_4578 M 0 (fun i => c i) 1 p.1 * aux_sym_8380 M p.1) (s := p.2)
      (fun t => by
        have := hz _ (aux_mem_lem_1557 aux_sym_7527 hp.1) (p.2 + t) (p.2 - t)
        rw [show (1 / 2 : ℂ) • (p.2 + t + (p.2 - t)) = p.2 by module,
          show (1 / 2 : ℂ) • (p.2 + t - (p.2 - t)) = t by module] at this
        simp only [aux_sym_669, ← mul_assoc] at this ⊢
        exact this) i j
    have n1 := aux_decl_148 aux_sym_4847 hM hp.1
    have e := congrArg (· / aux_sym_8380 M p.1 ^ 4) this
    simp only [sum_div, Prod.mk.eta] at e
    rw [eq_inv_mul_iff_mul_eq₀ (aux_sym_3930 aux_sym_4847 hM _ hp)]
    refine Eq.trans ?_ (e.trans (sum_congr rfl fun d _ => ?_))
    · show aux_sym_225 M (aux_sym_4578 M (0 + 0) _) _ _ * _ = _
      rw [add_zero, aux_lem_20005, congrArg (aux_sym_4578 M 0 _ · p.1) aux_sym_2156]
      simp only [aux_sym_225]; field_simp
    · simp only [aux_sym_225, show aux_decl_63 g p = (p.1, 0) from rfl]; ring
  obtain ⟨z, hz⟩ := complex_sum_eq_lem_71 aux_sym_7527 aux_sym_1193 hM 0 0
  have aux_sym_6691 : Q (aux_sym_5860 g M) (aux_sym_10825 g M) 6 (aux_sym_225 M (aux_sym_4578 M 0 0) (aux_sym_4354 i j)) := ((aux_sym_1850 (.inr true)).mul
    (((Q.aux_sym_39 univ fun d _ => (H d).aux_sym_828 (z d)).aux_sym_828 (1 / 2)).add (((aux_sym_8407 i).mul (aux_sym_8407 j)).mono (by omega)))).congr fun p hp => by
      rw [eq_inv_mul_iff_mul_eq₀ (aux_sym_3930 aux_sym_4847 hM _ hp), den]
      simp only [mul_add (z _), mul_sub (z _), ← mul_assoc (z _), sum_add_distrib, sum_sub_distrib, ← sum_mul,
        ← hz _ (aux_decl_177 aux_sym_7527 _ _) p hp.1]
      ring
  exact ((aux_sym_1850 (.inr true)).mul (((((H c).mono (by omega)).add (((a1 c i).mul (aux_sym_8407 j)).mono (by omega))).add
    (((a1 c j).mul (aux_sym_8407 i)).mono (by omega))).aux_sym_60 ((a1 c none).mul aux_sym_6691))).congr fun p hp => by
      rw [eq_inv_mul_iff_mul_eq₀ (aux_sym_3930 aux_sym_4847 hM _ hp), den]; ring

theorem aux_sym_9845 (aux_sym_8610 : complexSumDef_34) (aux_sym_4851 : AuxNs5340) (aux_sym_5636 : AuxNs1463) (ξ : complexDef_360 g × aux_sym_2711 g) (hb : 100 * (6 * g + 3) ≤ b)
    (h3 : ξ.1 = 0 ∨ ∀ c i k l, Q (aux_sym_5860 g M) (aux_sym_10825 g M) b fun p => aux_sym_225 M (aux_sym_3296 M c) (fun u => aux_sym_4354 i none u * u k * u l) p) :
    ∀ f ∈ aux_sym_10825 g M, AnalyticOnNhd ℂ f (aux_sym_5860 g M) ∧ Q (aux_sym_5860 g M) (aux_sym_10825 g M) (g + 4 + b) fun p => fderiv ℂ f p ξ := by
  have u4 : ∀ c i j k l F, (∀ u, F u = aux_sym_6281 i u * aux_sym_6281 j u * aux_sym_6281 k u * aux_sym_6281 l u) →
      Q (aux_sym_5860 g M) (aux_sym_10825 g M) b fun p => aux_sym_225 M (aux_sym_3296 M c) F (aux_decl_63 g p) := fun c i j k l F e => by
    obtain ⟨P, p1, p2⟩ := aux_sym_4851 g M hM c i j k l
    exact ((Q.eval (aux_lem_2383 aux_sym_7527 aux_sym_1193 aux_sym_4847 hM) p1).mono hb).congr fun p hp => by rw [aux_lem_20005, funext e]; exact p2 _ hp.1
  have d0 : Q (aux_sym_5860 g M) (aux_sym_10825 g M) b fun p => fderiv ℂ (aux_sym_255 (aux_sym_4578 M 0 0) 1) (aux_decl_63 g p) (aux_decl_63 g ξ) / aux_sym_8380 M p.1 :=
    aux_sym_10135 aux_sym_7527 (aux_lem_6751 aux_sym_7527 aux_sym_5636 hM) (complex_lem_246 aux_sym_7527) (aux_decl_63 g) (fun _ => rfl) _
      (fun k => of_complex_lem_538 aux_sym_7527 aux_sym_1193 hM 0 0 (aux_lem_23421 aux_sym_7527 (complex_lem_246 aux_sym_7527) (aux_lem_2488 aux_sym_7527 k)) (aux_decl_63 g) (fun _ => rfl) fun d =>
        u4 d none k none none _ fun u => by simp [aux_sym_6281])
      (.inr fun k l => of_complex_lem_538 aux_sym_7527 aux_sym_1193 hM 0 0 (aux_lem_23421 aux_sym_7527 (aux_lem_23421 aux_sym_7527 (complex_lem_246 aux_sym_7527) (aux_lem_2488 aux_sym_7527 k)) (aux_lem_2488 aux_sym_7527 l)) (aux_decl_63 g) (fun _ => rfl)
        fun d => u4 d none k l none _ fun u => by simp [aux_sym_6281])
  have aux_sym_6713 : ∀ f ∈ aux_sym_4746 g M, AnalyticOnNhd ℂ f (aux_sym_5860 g M) ∧ Q (aux_sym_5860 g M) (aux_sym_10825 g M) (1 + b) fun p => fderiv ℂ f p ξ := by
    rintro _ (⟨c, i, j, rfl⟩ | ⟨c, i, rfl⟩)
    · have d := fun p => complex_analytic_lem_129 aux_sym_7527 aux_sym_4847 hM aux_sym_5636 (aux_lem_14333 aux_sym_7527 aux_sym_5636 c) (aux_decl_177 aux_sym_7527 i j) (aux_decl_63 g) (fun _ => rfl) (p := p)
      exact ⟨fun p hp => (d p hp).1, (((aux_sym_10135 aux_sym_7527 (aux_lem_14333 aux_sym_7527 aux_sym_5636 c) (aux_decl_177 aux_sym_7527 i j) (aux_decl_63 g) (fun _ => rfl) (aux_decl_63 g ξ) (fun k =>
        u4 c i j k none _ fun u => (mul_one _).symm) (.inr fun k l => u4 c i j k l _ fun u => rfl)).mono
          (by omega)).aux_sym_60 ((Q.gen (.inl (.inl ⟨c, i, j, rfl⟩))).mul d0)).congr fun p hp => (d p hp).2 ξ⟩
    · have d := fun p => complex_analytic_lem_129 aux_sym_7527 aux_sym_4847 hM aux_sym_5636 (aux_lem_14333 aux_sym_7527 aux_sym_5636 c) (aux_decl_177 aux_sym_7527 i none) (.id ℂ _) (fun _ => rfl) (p := p)
      simp only [ContinuousLinearMap.id_apply] at d
      exact ⟨fun p hp => (d p hp).1, (((aux_sym_10135 aux_sym_7527 (aux_lem_14333 aux_sym_7527 aux_sym_5636 c) (aux_decl_177 aux_sym_7527 i none) (fun p => p) (fun _ => rfl) ξ (fun k =>
        ((aux_lem_27222 aux_sym_7527 aux_sym_1193 aux_sym_4847 hM aux_sym_8610 aux_sym_5636 c i k).mono (by omega)).congr fun p _ => aux_eq_lem_14612 (fun u => by simp [aux_sym_4354, aux_sym_6281]) p)
          (h3.imp id fun h => h c i)).mono (by omega)).aux_sym_60 ((Q.gen (.inl (.inr ⟨c, i, rfl⟩))).mul d0)).congr
            fun p hp => (d p hp).2 ξ⟩
  rintro f (h | ⟨a, rfl⟩)
  · exact (aux_sym_6713 f h).imp id fun h => h.mono (by omega)
  · exact (Q.aux_decl_130 (Q.aux_sym_1508 (aux_lem_17996 aux_sym_7527 hM aux_sym_5636) Set.subset_union_left ξ aux_sym_6713 (aux_lem_33112 aux_sym_7527 aux_sym_1193 hM a)) (fun _ => aux_sym_3930 aux_sym_4847 hM a)
      (.inr ⟨a, rfl⟩)).imp id fun h => h.mono (by omega)

theorem complex_deriv_mem_lem_3 (aux_sym_8610 : complexSumDef_34) (aux_sym_4851 : AuxNs5340) (aux_sym_5636 : AuxNs1463) (ξ : complexDef_360 g × aux_sym_2711 g) : ∀ f ∈ aux_sym_10825 g M, AnalyticOnNhd ℂ f (aux_sym_5860 g M) ∧
    Q (aux_sym_5860 g M) (aux_sym_10825 g M) (g + 4 + (8 + (g + 4 + 100 * (6 * g + 3)))) fun p => fderiv ℂ f p ξ := by
  refine aux_sym_9845 aux_sym_7527 aux_sym_1193 aux_sym_4847 hM aux_sym_8610 aux_sym_4851 aux_sym_5636 ξ (by omega) (.inr fun c i k l => (Q.aux_sym_1508 (aux_lem_17996 aux_sym_7527 hM aux_sym_5636) subset_rfl _
    (aux_sym_9845 aux_sym_7527 aux_sym_1193 aux_sym_4847 hM aux_sym_8610 aux_sym_4851 aux_sym_5636 (0, (1 : ℂ) • Pi.single l 1) le_rfl (.inl rfl))
      (aux_lem_27222 aux_sym_7527 aux_sym_1193 aux_sym_4847 hM aux_sym_8610 aux_sym_5636 c i k)).2.congr fun p hp => ?_)
  have d := (complex_analytic_lem_129 aux_sym_7527 aux_sym_4847 hM aux_sym_5636 (aux_lem_14333 aux_sym_7527 aux_sym_5636 c) (aux_decl_177 aux_sym_7527 i k) (.id ℂ _) (fun _ => rfl) hp).2 (0, (1 : ℂ) • Pi.single l 1)
  simp only [ContinuousLinearMap.id_apply] at d
  rw [show aux_decl_63 g (0, (1 : ℂ) • Pi.single l 1) = 0 from rfl, map_zero, zero_div, mul_zero, sub_zero,
    complex_deriv_eq_lem_32 aux_sym_7527 (aux_lem_14333 aux_sym_7527 aux_sym_5636 c) (aux_decl_177 aux_sym_7527 i k) hp.1, one_mul, ← aux_sym_225] at d
  exact (aux_eq_lem_14612 (fun u => by simp [aux_sym_4354, aux_sym_6281]) p).trans d.symm
end

theorem aux_sym_1215 (aux_sym_7527 : convexComplexExpDef) (aux_sym_1193 : auxDef_3595) (aux_sym_8610 : complexSumDef_34) (aux_sym_4847 : auxDef_13114) (aux_sym_4851 : AuxNs5340) (aux_sym_5636 : AuxNs1463) : C.AuxNs6113 := fun g M hM => by
  have s0 : aux_sym_4746 g M ⊆ Set.range (aux_sym_1112 M) := by
    rintro _ (⟨c, i, j, rfl⟩ | ⟨c, i, rfl⟩)
    exacts [⟨.inl (c, i, j), funext fun p => aux_eq_lem_2532 (c, i, j) (aux_decl_63 g p)⟩, ⟨.inr (c, i, none), funext (aux_eq_lem_2532 (c, i, none))⟩]
  have hb : 4096 * (g + 1) ≤ M := by
    have h1 : g < 2 ^ g := Nat.lt_two_pow_self
    have h2 : 2 ^ (12 + g) ≤ aux_sym_8248 2 (g + 8) := Nat.pow_le_pow_right two_pos (by show _ ≤ 2 ^ (g + 8); rw [pow_add]; omega)
    have h3 := (aux_le_lem_2757 (show 2 ≤ 3 by norm_num) (g + 8)).trans hM.1
    rw [pow_add] at h2
    omega
  have hb' : 8 + (g + 4 + (8 + (g + 4 + 100 * (6 * g + 3)))) ≤ M := by linarith
  refine ⟨_, inferInstance, den M, by simp [sq, two_mul], fun a => ⟨((aux_lem_33112 aux_sym_7527 aux_sym_1193 hM a).le s0).aux_decl_80, fun _ => aux_sym_3930 aux_sym_4847 hM a⟩,
    fun a => ?_⟩
  have q : Q (aux_sym_5860 g M) (aux_sym_10825 g M) 8 (Sum.elim (aux_sym_1112 M) (fun a p => (den M a p)⁻¹) a) := by
    rcases a with (a | a) | a
    · exact ((Q.gen (.inl (.inl ⟨a.1, a.2.1, a.2.2, rfl⟩))).mono (by omega)).congr fun p _ => aux_eq_lem_2532 a (aux_decl_63 g p)
    · exact (aux_lem_27222 aux_sym_7527 aux_sym_1193 aux_sym_4847 hM aux_sym_8610 aux_sym_5636 _ _ _).congr fun p _ => aux_eq_lem_2532 a p
    · exact (Q.gen (.inr ⟨a, rfl⟩)).mono (by omega)
  have k := fun ξ => Q.aux_sym_1508 (aux_lem_17996 aux_sym_7527 hM aux_sym_5636) subset_rfl ξ (complex_deriv_mem_lem_3 aux_sym_7527 aux_sym_1193 aux_sym_4847 hM aux_sym_8610 aux_sym_4851 aux_sym_5636 ξ) q
  refine ⟨(k 0).1, fun ξ => (((k ξ).2.mono hb').le ?_).aux_decl_80⟩
  rintro f (h | ⟨a, rfl⟩)
  · obtain ⟨a, rfl⟩ := s0 h
    exact ⟨.inl a, rfl⟩
  · exact ⟨.inr a, rfl⟩

end AuxNs893.C.AuxNs6113
