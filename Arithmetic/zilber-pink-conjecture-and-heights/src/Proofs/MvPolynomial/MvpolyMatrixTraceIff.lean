import Proofs.MvPolynomial.MvpolyMatrixFinrankMem6
import Proofs.MvPolynomial.MvpolyComplexEval9
import Proofs.MvPolynomial.MvpolyPolyMatrixEq86
import Proofs.Matrix.MatrixDetSubmoduleIff7
import Proofs.Matrix.MatrixSubgroupFinset

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.AuxNs5612
open MvPolynomial Matrix W W.AuxNs3346 aux_sym_7188.A aux_sym_10278.AuxNs3009
open aux_sym_6671.aux_sym_10665.P aux_sym_6671.L aux_sym_9078.aux_sym_3096 Filter Topology
open aux_sym_10665 (aux_sym_364 aux_decl_156 auxDef_10560 aux_sym_120 subalgebraComplexDef_3)
variable {D : AuxStruct54} {Γ Γ' : Subgroup (aux_sym_5527 D.n)} {γ : aux_sym_5527 D.n} {y : aux_sym_3583 D.n ℝ} {k p n : ℕ} {f 𝒥 : aux_sym_3583 D.n ℝ → ℂ} {κ : Type}
  {z : aux_sym_3583 D.n ℝ → κ → ℂ}
theorem aux_iff_lem_1079 : aux_sym_4509 D Γ 1 k f ↔ f ∈ D.aux_sym_4913 ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k * f y := by
  exact J.aux_iff_lem_1079
theorem aux_decl_416 (h : γ ∈ D.aux_sym_5807 3) : auxDef_4889 D.L D.y₀ γ := by
  exact (((aux_lem_8125 D 3).1 γ).1 h).1
theorem aux_lem_17380 (h : γ ∈ D.aux_sym_5807 3) (m : aux_sym_5458 D k y) : aux_sym_5458 D k (aux_sym_47 γ y) := by
  have e : aux_sym_816 (aux_sym_3395 γ) y = aux_sym_47 γ y := congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
  have i : aux_sym_3395 γ * aux_sym_3395 γ⁻¹ = 1 := (aux_eq_lem_10532 γ).1
  simpa only [one_pow, mul_one, e] using aux_sym_6529.aux_sym_7990.aux_lem_21359 (α := aux_sym_3395 γ) ((aux_lem_8125 D 3).2 γ (aux_decl_416 h)) (aux_sym_6529.aux_sym_7990.aux_lem_11501 _)
    ((congrArg (matrixDef_334 1) (inv_eq_right_inv i)).mpr (aux_sym_6529.aux_sym_7990.aux_lem_11501 γ⁻¹.1)) m

theorem aux_sym_10745 {ι : Type} {g h : ι → aux_sym_3583 D.n ℝ → ℂ} (hg : ∀ j, D.aux_sym_8435 (g j)) (hh : ∀ j, D.aux_sym_8435 (h j)) (n0 : ∀ y ∈ D.X, ∃ j, g j y ≠ 0)
    (e : ∀ i j, ∀ y ∈ D.X, h i y * g j y = h j y * g i y) : ∃ φ, D.aux_sym_8435 φ ∧ ∀ j, ∀ y ∈ D.X, h j y = φ y * g j y := by
  choose G g1 g2 using hg
  choose H h1 h2 using hh
  have : Nonempty ι := (n0 _ aux_sym_4150).nonempty
  choose! j hj using show ∀ v ∈ D.co D.y₀ '' D.X, ∃ j, G j v ≠ 0 by
    rintro _ ⟨y, m, rfl⟩
    exact (n0 y m).imp fun j a => g2 j y m ▸ a
  have e2 : ∀ i, ∀ v ∈ D.co D.y₀ '' D.X, H i v = H (j v) v * (G (j v) v)⁻¹ * G i v := by
    rintro i _ ⟨y, m, rfl⟩
    rw [mul_right_comm, eq_mul_inv_iff_mul_eq₀ (hj _ ⟨y, m, rfl⟩), ← g2 _ y m, ← g2 _ y m, ← h2 _ y m, ← h2 _ y m, e _ _ y m]
  refine ⟨_, ⟨fun v => H (j v) v * (G (j v) v)⁻¹, fun v m => ?_, fun _ _ => rfl⟩, fun i y m => by
    rw [h2 i y m, g2 i y m]; exact e2 i _ ⟨y, m, rfl⟩⟩
  refine ((h1 (j v) v m).mul ((g1 (j v) v m).inv (hj v m))).congr_of_eventuallyEq ?_ rfl
  filter_upwards [(g1 (j v) v m).continuousWithinAt.tendsto.eventually_ne (hj v m), self_mem_nhdsWithin] with w a b
  exact (eq_mul_inv_iff_mul_eq₀ a).2 (e2 _ w b).symm

variable (D Γ p n 𝒥 z) in
structure aux_sym_9860 : Prop where
  n0 : 0 < n
  aux_sym_3336 : ∀ y ∈ D.X, 𝒥 y ≠ 0
  z0 : ∀ y ∈ D.X, z y ≠ 0
  ir : D.auxDef_5201 D.X
  aux_sym_5355 : ∀ P : MvPolynomial κ ℂ, P.IsHomogeneous n → (fun y => 𝒥 y * eval (z y) P) ∈ D.aux_sym_4913
  law : ∀ γ ∈ Γ, ∀ y ∈ D.X, ∃ σ : ℂ, z (aux_sym_47 γ y) = σ • z y ∧ 𝒥 (aux_sym_47 γ y) * σ ^ n = D.aux_sym_9256 (aux_sym_364 D γ) y ^ p * 𝒥 y
section
variable (h : aux_sym_9860 D Γ p n 𝒥 z) {j : ℕ} {P : MvPolynomial κ ℂ}
include h
theorem aux_sym_9860.aux_decl_349 (hP : P.IsHomogeneous (n * j)) : aux_sym_4509 D Γ 1 (p * j) fun y => 𝒥 y ^ j * eval (z y) P := by
  refine aux_iff_lem_1079.2 ⟨?_, fun γ a y m => ?_⟩
  · replace hP : P ∈ homogeneousSubmodule κ ℂ n ^ j := by
      rwa [← homogeneousSubmodule_one_pow, ← pow_mul, homogeneousSubmodule_one_pow]
    induction j generalizing P with
    | zero =>
      obtain ⟨c, rfl⟩ := Submodule.mem_one.1 (pow_zero (homogeneousSubmodule κ ℂ n) ▸ hP)
      exact aux_sym_9876 ((aux_sym_10006 D).algebraMap_mem c) fun y _ => by simp
    | succ j ih =>
      refine Submodule.mul_induction_on (C := fun P => (fun y => 𝒥 y ^ (j + 1) * eval (z y) P) ∈ D.aux_sym_4913)
        (pow_succ (homogeneousSubmodule κ ℂ n) j ▸ hP) (fun a ha b hb => ?_) fun a b ha hb => ?_
      · exact aux_sym_9876 ((aux_sym_10006 D).mul_mem (ih ha) (h.aux_sym_5355 b hb)) fun y _ => by simp only [map_mul, Pi.mul_apply]; ring
      · exact aux_sym_9876 ((aux_sym_10006 D).add_mem ha hb) fun y _ => by simp only [map_add, Pi.add_apply]; ring
  · obtain ⟨σ, e1, e2⟩ := h.law γ a y m
    rw [e1, aux_eq_lem_10476 hP, pow_mul, pow_mul, ← mul_assoc, ← mul_pow, e2, mul_pow, mul_assoc]
theorem aux_sym_9860.aux_sym_9569 (hP : P.IsHomogeneous j) : aux_sym_4509 D Γ 1 (p * j) fun y => 𝒥 y ^ j * eval (z y) P ^ n := by
  have := h.aux_decl_349 (P := P ^ n) (mul_comm j n ▸ hP.pow n)
  simpa only [_root_.map_pow] using this
theorem aux_sym_9860.nz (m : y ∈ D.X) {c : ℂ} (e : 𝒥 y ^ j * c ^ n = 0) : c = 0 := by
  exact pow_eq_zero_iff h.n0.ne' |>.1 ((mul_eq_zero.1 e).resolve_left (pow_ne_zero _ (h.aux_sym_3336 y m)))
theorem aux_sym_9860.aux_lem_114 (hf : D.aux_sym_8435 f) (hP : P.IsHomogeneous j) (e : ∀ y ∈ D.X, eval (z y) P ≠ 0 → f y = 0) :
    (∀ y ∈ D.X, f y = 0) ∨ ∀ y ∈ D.X, eval (z y) P = 0 := by
  refine (h.ir _ _ hf (aux_iff_lem_1079.1 (h.aux_sym_9569 hP)).1.1 fun y m => ?_).imp_right fun a y m => h.nz m (a y m)
  by_cases c : eval (z y) P = 0
  · rw [c, zero_pow h.n0.ne', mul_zero, mul_zero]
  · rw [e y m c, zero_mul]
theorem aux_sym_9860.aux_sym_4779 : auxDef_5201 D.X 1 z := by
  intro j j' P P' a b e
  refine (h.aux_lem_114 (aux_iff_lem_1079.1 (h.aux_sym_9569 a)).1.1 b fun y m c => ?_).imp_left fun a y m => h.nz m (a y m)
  rw [(mul_eq_zero.1 ((map_mul _ _ _).symm.trans (e y m))).resolve_right c, zero_pow h.n0.ne', mul_zero]
theorem aux_sym_9860.aux_sym_10448 {e Δ Q : ℕ} {B : ℝ} (aux_sym_9439 : ∀ j N (f : Fin N → aux_sym_3583 D.n ℝ → ℂ), (∀ i, aux_sym_4509 D Γ 1 (p * j) (f i)) →
      LinearIndependent ℂ (fun i (y : D.X) => f i y) → N ≤ Δ * (j + 1) ^ e) {S : Set _} (s1 : ∀ y ∈ S, y ∈ D.X ∧ AuxNs173 B (z y))
    (s2 : ∀ j ≤ Q, ∀ f, aux_sym_4509 D Γ 1 (p * j) f → (∀ y ∈ S, f y = 0) → ∀ y ∈ D.X, f y = 0) : aux_sym_10453 D.X 1 z e Δ Q B := by
  refine ⟨h.aux_sym_4779, fun j N P a b => ?_, S, fun y m => (s1 y m).1, fun y m => by simpa using (s1 y m).2.2, fun j l P a b y m =>
    h.nz m (s2 j l _ (h.aux_sym_9569 a) (fun y m => by rw [b y m, zero_pow h.n0.ne', mul_zero]) y m)⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.z0 _ aux_sym_4150)
  have x := isHomogeneous_X_pow (R := ℂ) i (n * j - j)
  refine aux_sym_9439 j N _ (fun t => h.aux_decl_349 (P := P t * X i ^ (n * j - j)) ?_) (Fintype.linearIndependent_iff.2 fun c hc => ?_)
  · simpa only [Nat.add_sub_cancel' (Nat.le_mul_of_pos_left j h.n0)] using IsHomogeneous.mul (a t) x
  refine Fintype.linearIndependent_iff.1 b c (funext fun y => ?_)
  rcases h.aux_sym_4779 _ _ (∑ t, c t • P t) _ ((homogeneousSubmodule κ ℂ j).sum_mem fun t _ => Submodule.smul_mem _ _ (a t)) x
    fun y m => mul_left_cancel₀ (pow_ne_zero j (h.aux_sym_3336 y m)) (by
      simpa [Finset.sum_mul, Finset.mul_sum, smul_eval, mul_assoc, mul_left_comm] using congrFun hc ⟨y, m⟩) with q | q
  · simpa [smul_eval] using q y y.2
  · exact absurd (by simpa using q _ aux_sym_4150) (not_and_of_not_left _ hi)

theorem aux_sym_9860.gen [Fintype κ] {e Δ Q m ρ δ : ℕ} {B β β' : ℝ} (aux_sym_10448 : aux_sym_10453 D.X 1 z e Δ Q B) (aux_sym_9577 : 0 ≤ B) (aux_sym_3389 : 0 ≤ β)
    (hQ : n * (k + δ) + n * δ ≤ Q) {𝒟 : Fin m → MvPolynomial κ ℂ} (d1 : ∀ j, aux_sym_8288 β δ (𝒟 j)) (d0 : ∀ y ∈ D.X, ∃ j, eval (z y) (𝒟 j) ≠ 0)
    (hρ : (m + 1) * (Δ * (n * (k + δ) + 1) ^ e) ≤ ρ) (aux_sym_8407 : n * β ≤ β') (aux_sym_6691 : ρ + ρ * (2 + (n * β + Q * B) + ρ) ≤ β')
    (aux_sym_3011 : ∀ f g φ, aux_sym_4509 D Γ 1 (p * k + p * δ) f → aux_sym_4509 D Γ 1 (p * δ) g → (∃ y ∈ D.X, g y ≠ 0) → D.aux_sym_8435 φ →
      (∀ y ∈ D.X, f y = φ y * g y) → aux_sym_4509 D Γ 1 (p * k) φ) :
    ∃ N ≤ ρ, ∃ ψ : aux_sym_3583 D.n ℝ → Fin N → ℂ, (∀ t, aux_sym_4509 D Γ 1 (p * k) (ψ · t)) ∧ (∀ f ∈ D.aux_sym_4913, ∀ i (Q : MvPolynomial κ ℂ),
      Q.IsHomogeneous i → (∃ y ∈ D.X, eval (z y) Q ≠ 0) → (∀ j, ∃ R : MvPolynomial κ ℂ, R.IsHomogeneous (δ + n * k) ∧ ∀ y ∈ D.X,
        eval (z y) Q ≠ 0 → f y / 𝒥 y ^ k * eval (z y) (𝒟 j) = eval (z y) R) → ∃ c, ∀ y ∈ D.X, f y = c ⬝ᵥ ψ y) ∧
      ∀ y ∈ D.X, ∀ b, AuxNs173 b (z y) → AuxNs173 (β' + n * (k + δ) * b) (Sum.elim (fun i => (𝒥 y * z y i ^ n) ^ k) (ψ y)) := by
  have e1 := fun j => (d1 j).pow n
  obtain ⟨N, n1, R, r1, r2, aux_sym_1252⟩ := aux_sym_6351 aux_sym_10448 aux_sym_9577 (by positivity) hQ e1 hρ
  have aux_sym_6713 : ∀ y ∈ D.X, ∃ j, 𝒥 y ^ δ * eval (z y) (𝒟 j ^ n) ≠ 0 := fun y m => (d0 y m).imp fun j a c =>
    a (h.nz m (by rwa [_root_.map_pow] at c))
  choose ψ p1 p2 using fun t => aux_sym_10745 (fun j => (aux_iff_lem_1079.1 (h.aux_decl_349 (e1 j).1)).1.1) (fun j => (aux_iff_lem_1079.1 (h.aux_decl_349 (r1 t j).1)).1.1) aux_sym_6713
    fun i j y m => by
      have := r2 t i j y m
      rw [map_sub, map_mul, map_mul] at this
      linear_combination 𝒥 y ^ (k + δ) * 𝒥 y ^ δ * this
  refine ⟨N, n1, fun y t => ψ t y, fun t => (aux_sym_6713 _ aux_sym_4150).elim fun j a => aux_sym_3011 _ _ _ (mul_add p k δ ▸ h.aux_decl_349 (r1 t j).1) (h.aux_decl_349 (e1 j).1)
    ⟨_, aux_sym_4150, a⟩ (p1 t) (p2 t j), fun f aux_sym_4243 i Q aux_sym_1323 ⟨y₀, aux_sym_1492, aux_sym_4257⟩ aux_sym_9620 => ?_, fun y m b ⟨z0, l, aux_sym_7933, l1⟩ => ?_⟩
  · choose R' t1 t2 using aux_sym_9620
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.n0.ne'
    have aux_sym_9222 : ∀ j, (R' j * 𝒟 j ^ n).IsHomogeneous ((n + 1) * (k + δ)) := fun j => by
      convert (t1 j).mul ((d1 j).1.pow n) using 1
      rw [Nat.succ_eq_add_one]; ring
    have aux_sym_8421 : ∀ j, ∀ y ∈ D.X, f y * (𝒥 y ^ δ * eval (z y) (𝒟 j ^ (n + 1))) - 𝒥 y ^ (k + δ) * eval (z y) (R' j * 𝒟 j ^ n) = 0 := fun j =>
      (h.aux_lem_114 ((aux_sym_10006 D).sub_mem ((aux_sym_10006 D).mul_mem aux_sym_4243 (aux_iff_lem_1079.1 (h.aux_decl_349 (e1 j).1)).1) (aux_iff_lem_1079.1 (h.aux_decl_349 (aux_sym_9222 j))).1).1 aux_sym_1323 fun y m c => by
        have := pow_ne_zero k (h.aux_sym_3336 y m)
        simp only [Pi.sub_apply, Pi.mul_apply, map_mul, _root_.map_pow, ← t2 j y m c, Nat.succ_eq_add_one]
        field_simp
        ring).resolve_right fun a => aux_sym_4257 (a _ aux_sym_1492)
    obtain ⟨c, hc⟩ := aux_sym_1252 _ aux_sym_9222 fun i j y m => mul_left_cancel₀ (pow_ne_zero (k + δ) (h.aux_sym_3336 y m)) (by
      rw [map_sub, map_mul _ _ (_ ^ n.succ), map_mul _ _ (_ ^ n.succ)]
      linear_combination eval (z y) (𝒟 i ^ (n + 1)) * aux_sym_8421 j y m - eval (z y) (𝒟 j ^ (n + 1)) * aux_sym_8421 i y m)
    refine ⟨c, fun y m => (aux_sym_6713 y m).elim fun j a => mul_right_cancel₀ a ((sub_eq_zero.1 (aux_sym_8421 j y m)).trans ?_)⟩
    rw [hc j y m, dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by rw [mul_left_comm, p2 t j y m, mul_assoc]
  · obtain ⟨j, a⟩ := aux_sym_6713 y m
    obtain ⟨i, hi⟩ := Function.ne_iff.1 z0
    have aux_sym_3336 := h.aux_sym_3336 y m
    refine ⟨fun c => pow_ne_zero k (mul_ne_zero aux_sym_3336 (pow_ne_zero n hi)) (congrFun c (.inl i)),
      l ^ (n * (k + δ)) * (𝒥 y ^ δ * eval (z y) (𝒟 j ^ n)) / 𝒥 y ^ (k + δ), div_ne_zero (mul_ne_zero (pow_ne_zero _ aux_sym_7933) a)
      (pow_ne_zero _ aux_sym_3336), ?_⟩
    rintro (i | t)
    · refine aux_sym_3091.mono (B := n * β + (n * δ : ℕ) * b + (n * k : ℕ) * b) ?_ (by push_cast; linarith)
      convert aux_sym_3091.mul ((e1 j).2 b (l • z y) l1) (aux_sym_3091.pow (l1 i) (n * k)) using 1
      rw [aux_eq_lem_10476 (e1 j).1, Sum.elim_inl]
      field_simp
      ring
    · refine aux_sym_3091.mono ?_ (show β' + (n * (k + δ) : ℕ) * b ≤ _ by push_cast; rfl)
      convert ((r1 t j).mono aux_sym_6691).2 b (l • z y) l1 using 1
      rw [aux_eq_lem_10476 (r1 t j).1, Sum.elim_inr, div_mul_eq_mul_div, mul_assoc, mul_comm _ (ψ t y), ← p2 t j y m]
      field_simp
end

theorem aux_sym_7718 (cn : auxDef_10560) (δ : aux_sym_5527 D.n) (h : γ ∈ D.aux_sym_5807 3) (m : y ∈ D.X) :
    aux_sym_120 D δ k f (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k * aux_sym_120 D (δ * γ) k f y := by
  rw [aux_sym_120, aux_sym_120, aux_sym_1428, (aux_sym_8275 cn (aux_decl_416 h) m).2.1, aux_sym_10665.P.aux_sym_10662, mul_pow, mul_div_assoc', mul_comm (_ ^ k) (_ ^ k),
    mul_div_mul_left _ _ (pow_ne_zero k (aux_sym_8275 cn (aux_decl_416 h) m).1)]
theorem aux_eq_lem_1600 (cn : auxDef_10560) (L : Γ ≤ D.aux_sym_5807 3) (hf : aux_sym_4509 D Γ 1 k f) (h : γ ∈ Γ) (m : y ∈ D.X) : aux_sym_120 D γ k f y = f y := by
  rw [aux_sym_120, (aux_iff_lem_1079.1 hf).2 γ h y m, mul_div_cancel_left₀ _ (pow_ne_zero k (aux_sym_8275 cn (aux_decl_416 (L h)) m).1)]
theorem trace (cn : auxDef_10560) (h_step_5116 : subalgebraComplexDef_3) (L : Γ ≤ D.aux_sym_5807 3) (L' : Γ' ≤ D.aux_sym_5807 3) [Fintype (Γ ⧸ Γ'.subgroupOf Γ)] (hf : aux_sym_4509 D Γ' 1 k f) :
    aux_sym_4509 D Γ 1 k fun y => ∑ q : Γ ⧸ Γ'.subgroupOf Γ, aux_sym_120 D (q.out⁻¹ : Γ) k f y := by
  refine aux_iff_lem_1079.2 ⟨aux_sym_5526 _ fun q => ((h_step_5116 D).2.2 _ k f (aux_decl_416 (L (q.out⁻¹).2))).1 (aux_iff_lem_1079.1 hf).1, fun γ a y m => ?_⟩
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (MulAction.toPerm (⟨γ, a⟩⁻¹ : Γ)) _ _ fun q => ?_
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (Γ'.subgroupOf Γ) ((⟨γ, a⟩⁻¹ : Γ) • q.out)
  rw [MulAction.Quotient.mk_smul_out] at e
  rw [aux_sym_7718 cn _ (L a) m, MulAction.toPerm_apply, e, smul_eq_mul, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]
  congr 1
  have l := L (q.out⁻¹ * ⟨γ, a⟩).2
  have := (aux_eq_lem_1600 cn L' hf (h⁻¹).2 (aux_sym_9938 (aux_decl_416 l) m)).symm.trans (aux_sym_7718 cn _ l m)
  exact (div_eq_iff (pow_ne_zero k (aux_sym_8275 cn (aux_decl_416 l) m).1)).2 (this.trans (mul_comm _ _))

theorem aux_lem_9112 {P Q : ℕ → Prop} (a : aux_sym_9078.AuxNs1460 P) (b : aux_sym_9078.AuxNs1460 Q) : aux_sym_9078.AuxNs1460 fun M => P M ∧ Q M := by
  obtain ⟨⟨m, m0, a⟩, m', m1, b⟩ := And.intro a b
  exact ⟨_, Nat.mul_pos m0 m1, fun M M0 d => ⟨a M M0 (dvd_of_mul_right_dvd d), b M M0 (dvd_of_mul_left_dvd d)⟩⟩
theorem aux_eq_lem_16255 {g M N : ℕ} (n0 : 0 < N) : ∃ ι : aux_sym_9078.aux_sym_6119 g M → aux_sym_9078.aux_sym_6119 g (M * N), ∀ τ i, aux_sym_9078.aux_sym_9136 (M * N) τ (ι i) = aux_sym_9078.aux_sym_9136 M τ i := by
  refine ⟨fun i a => ⟨i a * N, Nat.mul_lt_mul_of_pos_right (i a).2 n0⟩, fun τ i => congrArg (aux_sym_9078.aux_sym_5344 τ) (funext fun a => ?_)⟩
  push_cast
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.2 n0.ne')
theorem of_complex_lem_275 {x : κ → ℂ} {β β' : ℝ} (h : AuxNs173 β x) (l : β ≤ β') : AuxNs173 β' x := by
  exact ⟨h.1, h.2.imp fun _ a => ⟨a.1, fun i => aux_sym_3091.mono (a.2 i) l⟩⟩
theorem aux_sym_2392 (M p b n G c₁ aux_sym_1945 cd cr cs aux_sym_1771 : ℕ) : ∃ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₀ a : ℕ, ∀ W, 2 ≤ W →
    W * (W + 6 * (M * (3 * W)) ^ 2) ^ aux_sym_1945 ≤ W ^ a₁ ∧ W ^ cd * W ^ a₁ * p ^ n ≤ W ^ a₂ ∧ (W ^ a₂ + 2) ^ cr ≤ W ^ a₃ ∧
    W ^ a₃ + (b * (W + W ^ a₃) + b * W ^ a₃) ≤ W ^ a₄ ∧ (W + W ^ a₁ + p * W ^ a₄) ^ cs ≤ W ^ a₅ ∧
    ((W + W ^ a₅) ^ c₁ + 3 * W + 2) ^ aux_sym_1771 ≤ W ^ a₆ ∧ (M * (3 * W)) ^ G ≤ W ^ a₇ ∧
    W ^ a₇ * W ^ a₃ + (W ^ a₂ + W ^ a₇ + W ^ a₆ + 2) ^ cr ≤ W ^ a₈ ∧ (W ^ a₃ + 1) * (W ^ a₂ * (b * (W + W ^ a₃) + 1) ^ n) ≤ W ^ a₉ ∧
    b * W ^ a₈ + (W ^ a₉ + W ^ a₉ * (2 + (b * W ^ a₈ + W ^ a₄ * W ^ a₆) + W ^ a₉)) ≤ W ^ a₀ ∧
    W ^ a₉ + (W ^ a₁ + W ^ a₁ * (W ^ a₀ + b * (W + W ^ a₃) * (W ^ c₁ + 3 * W + 2) ^ aux_sym_1771 + W * W ^ c₁)) ≤ W ^ a := by
  obtain ⟨a₁, p1⟩ : aux_sym_5800 fun W => W * (W + 6 * (M * (3 * W)) ^ 2) ^ aux_sym_1945 := by
    repeat' with_reducible first | exact aux_sym_5800.const _ | exact aux_sym_5800.aux_decl_6 | apply aux_sym_5800.add | apply aux_sym_5800.mul | apply aux_sym_5800.pow
  obtain ⟨a₂, p2⟩ : aux_sym_5800 fun W => W ^ cd * W ^ a₁ * p ^ n := by
    repeat' with_reducible first | exact aux_sym_5800.const _ | exact aux_sym_5800.aux_decl_6 | apply aux_sym_5800.add | apply aux_sym_5800.mul | apply aux_sym_5800.pow
  obtain ⟨a₃, aux_sym_838⟩ : aux_sym_5800 fun W => (W ^ a₂ + 2) ^ cr := by
    repeat' with_reducible first | exact aux_sym_5800.const _ | exact aux_sym_5800.aux_decl_6 | apply aux_sym_5800.add | apply aux_sym_5800.mul | apply aux_sym_5800.pow
  obtain ⟨a₄, aux_sym_2364⟩ : aux_sym_5800 fun W => W ^ a₃ + (b * (W + W ^ a₃) + b * W ^ a₃) := by
    repeat' with_reducible first | exact aux_sym_5800.const _ | exact aux_sym_5800.aux_decl_6 | apply aux_sym_5800.add | apply aux_sym_5800.mul | apply aux_sym_5800.pow
  obtain ⟨a₅, aux_sym_7726⟩ : aux_sym_5800 fun W => (W + W ^ a₁ + p * W ^ a₄) ^ cs := by
    repeat' with_reducible first | exact aux_sym_5800.const _ | exact aux_sym_5800.aux_decl_6 | apply aux_sym_5800.add | apply aux_sym_5800.mul | apply aux_sym_5800.pow
  obtain ⟨a₆, aux_sym_8279⟩ : aux_sym_5800 fun W => ((W + W ^ a₅) ^ c₁ + 3 * W + 2) ^ aux_sym_1771 := by
    repeat' with_reducible first | exact aux_sym_5800.const _ | exact aux_sym_5800.aux_decl_6 | apply aux_sym_5800.add | apply aux_sym_5800.mul | apply aux_sym_5800.pow
  obtain ⟨a₇, aux_sym_9678⟩ : aux_sym_5800 fun W => (M * (3 * W)) ^ G := by
    repeat' with_reducible first | exact aux_sym_5800.const _ | exact aux_sym_5800.aux_decl_6 | apply aux_sym_5800.add | apply aux_sym_5800.mul | apply aux_sym_5800.pow
  obtain ⟨a₈, aux_sym_9482⟩ : aux_sym_5800 fun W => W ^ a₇ * W ^ a₃ + (W ^ a₂ + W ^ a₇ + W ^ a₆ + 2) ^ cr := by
    repeat' with_reducible first | exact aux_sym_5800.const _ | exact aux_sym_5800.aux_decl_6 | apply aux_sym_5800.add | apply aux_sym_5800.mul | apply aux_sym_5800.pow
  obtain ⟨a₉, h_step_15049⟩ : aux_sym_5800 fun W => (W ^ a₃ + 1) * (W ^ a₂ * (b * (W + W ^ a₃) + 1) ^ n) := by
    repeat' with_reducible first | exact aux_sym_5800.const _ | exact aux_sym_5800.aux_decl_6 | apply aux_sym_5800.add | apply aux_sym_5800.mul | apply aux_sym_5800.pow
  obtain ⟨a₀, p0⟩ : aux_sym_5800 fun W => b * W ^ a₈ + (W ^ a₉ + W ^ a₉ * (2 + (b * W ^ a₈ + W ^ a₄ * W ^ a₆) + W ^ a₉)) := by
    repeat' with_reducible first | exact aux_sym_5800.const _ | exact aux_sym_5800.aux_decl_6 | apply aux_sym_5800.add | apply aux_sym_5800.mul | apply aux_sym_5800.pow
  obtain ⟨a, p⟩ : aux_sym_5800 fun W => W ^ a₉ + (W ^ a₁ + W ^ a₁ * (W ^ a₀ + b * (W + W ^ a₃) * (W ^ c₁ + 3 * W + 2) ^ aux_sym_1771 + W * W ^ c₁)) := by
    repeat' with_reducible first | exact aux_sym_5800.const _ | exact aux_sym_5800.aux_decl_6 | apply aux_sym_5800.add | apply aux_sym_5800.mul | apply aux_sym_5800.pow
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, fun W h => ⟨p1 W h, p2 W h, aux_sym_838 W h, aux_sym_2364 W h, aux_sym_7726 W h, aux_sym_8279 W h, aux_sym_9678 W h, aux_sym_9482 W h, h_step_15049 W h, p0 W h, p W h⟩⟩

theorem aux_decl_44 (cn : auxDef_10560) (h_step_5116 : subalgebraComplexDef_3) {Y N : ℕ} (L : Γ ≤ D.aux_sym_5807 3) (L' : AuxNs5727 D Γ' Y) {ψ : aux_sym_3583 D.n ℝ → Fin N → ℂ}
    (h1 : ∀ t, aux_sym_4509 D Γ' 1 (p * k) (ψ · t)) (h2 : ∀ f, aux_sym_4509 D Γ 1 (p * k) f → ∃ c, ∀ y ∈ D.X, f y = c ⬝ᵥ ψ y) :
    ∃ φ : aux_sym_3583 D.n ℝ → Fin N → ℂ, Span D D.X (aux_sym_4509 D Γ 1 (p * k)) φ ∧ ∀ y ∈ D.X, ∀ β β' : ℝ, 0 ≤ β + k * β' → z y ≠ 0 →
      (∀ γ ∈ Γ, z (aux_sym_47 γ y) ≠ 0 ∧ AuxNs173 β (Sum.elim (fun i => z (aux_sym_47 γ y) i ^ k) (ψ (aux_sym_47 γ y))) ∧
        AuxNs173 β' (Sum.elim (z (aux_sym_47 γ y)) (D.aux_sym_9256 (aux_sym_364 D γ) y ^ p • z y))) → AuxNs173 (Y + Y * (β + k * β')) (Sum.elim (fun i => z y i ^ k) (φ y)) := by
  have _ : Fintype (Γ ⧸ Γ'.subgroupOf Γ) := Subgroup.fintypeOfIndexNeZero (mt (Subgroup.relIndex_eq_zero_of_le_right L) L'.2.1.ne')
  have c1 : (Fintype.card (Γ ⧸ Γ'.subgroupOf Γ) : ℝ) ≤ Y := Nat.cast_le.2 (Nat.card_eq_fintype_card.ge.trans
    ((Subgroup.relIndex_le_of_le_right L L'.2.1.ne').trans L'.2.2))
  refine ⟨fun y t => ∑ q : Γ ⧸ Γ'.subgroupOf Γ, aux_sym_120 D (q.out⁻¹ : Γ) (p * k) (ψ · t) y, ⟨fun t => trace cn h_step_5116 L L'.1 (h1 t),
    fun f hf => ?_⟩, fun y m β β' aux_sym_3389 z0 h => ?_⟩
  · obtain ⟨c, hc⟩ := h2 f hf
    refine ⟨(Fintype.card (Γ ⧸ Γ'.subgroupOf Γ) : ℂ)⁻¹ • c, fun y m => ?_⟩
    rw [smul_dotProduct, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), ← nsmul_eq_mul,
      ← Finset.card_univ, ← Finset.sum_const]
    simp only [dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← aux_eq_lem_1600 cn L hf (q.out⁻¹).2 m, aux_sym_120, hc _ (aux_sym_9938 (aux_decl_416 (L (q.out⁻¹).2)) m), dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => mul_div_assoc _ _ _
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 z0
    have := card_sum_of_complex_lem (fun e => pow_ne_zero k hi (congrFun e i)) fun q : Γ ⧸ Γ'.subgroupOf Γ => of_complex_lem_125 z0 (h _ (q.out⁻¹).2).1
      (pow_ne_zero p (aux_sym_8275 cn (aux_decl_416 (L (q.out⁻¹).2)) m).1) k (h _ (q.out⁻¹).2).2.1 (h _ (q.out⁻¹).2).2.2
    refine of_complex_lem_275 ?_ (add_le_add c1 (mul_le_mul_of_nonneg_right c1 aux_sym_3389))
    simpa only [Finset.sum_fn, aux_sym_120, pow_mul] using this

theorem aux_decl_200 (lv : aux_sym_9078.auxDef_1590) (a2 : aux_sym_9078.aux_sym_10) (aux_sym_10256 : F.aux_sym_3740) (cn : auxDef_10560) (h_step_5116 : subalgebraComplexDef_3) (mu : aux_sym_10278.auxDef_3514) (aux_sym_5344 : aux_sym_10278.auxDef_502) (up : aux_sym_10278.auxDef_9595) (aux_sym_8874 : aux_sym_10278.auxDef_9806)
    (aux_sym_4919 : U.mvpolyComplexEvalDef_40) (aux_sym_9439 : aux_sym_10278.auxDef_10271) (aux_sym_3011 : aux_sym_10278.auxDef_8152) (aux_sym_4091 : aux_sym_10278.auxDef_1968) : U.auxDef_6616 := by
  intro g
  obtain ⟨M₀, m0, H⟩ := aux_lem_9112 (aux_lem_9112 (lv g) (mu g)) (aux_lem_9112 (aux_sym_5344 g) (aux_lem_9112 (aux_sym_8874 g) (aux_sym_4919 g)))
  refine ⟨M₀, m0, fun M M0 aux_sym_3308 D₀ n q p b c₁ s₀ g₀ aux_sym_3389 p0 aux_sym_9404 => ?_⟩
  obtain ⟨⟨-, -, mu⟩, ⟨aux_sym_1771, aux_sym_5344⟩, aux_sym_8874, aux_sym_4919⟩ := H M M0 aux_sym_3308
  choose aux_sym_6769 h_step_23346 using aux_sym_8622
  obtain ⟨cr, hr⟩ := (Set.finite_range fun e : Fin (n + 1) => aux_sym_6769 e).bddAbove
  obtain ⟨⟨aux_sym_1945, up⟩, ⟨cd, aux_sym_9439⟩, cs, aux_sym_4091⟩ := And.intro (up n g q) (And.intro (aux_sym_9439 D₀ s₀ n) (aux_sym_4091 n))
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₀, a, pb⟩ := aux_sym_2392 M p (2 * b) n (Fintype.card (aux_sym_9078.aux_sym_6975 g)) c₁ aux_sym_1945 cd cr cs aux_sym_1771
  refine ⟨a, fun D ι r τ B 𝒥 Γ d k s hn aux_sym_10091 aux_sym_3836 t L h_step_10505 sp fr => ?_⟩
  have d0 : 0 < 3 * d := by have := sp.1; omega
  obtain ⟨⟨⟨𝒯, lv⟩, -, mu'⟩, -⟩ := H (M * (3 * d)) (Nat.mul_pos M0 d0) (aux_sym_3308.mul_right _)
  obtain ⟨aux_sym_4919, so'⟩ := aux_sym_4919 D r τ B q p b 𝒥 Γ B d aux_sym_3389 p0 s aux_sym_3836 t aux_sym_9404 L sp
  obtain ⟨Γ₁, L₁, u⟩ := up D 1 r τ B hn s aux_sym_10091.2.2.2.2.1 aux_sym_3836 rfl (6 * (M * (3 * d)) ^ 2) (by positivity)
  obtain ⟨j, hj⟩ := aux_eq_lem_16255 (g := g) (M := M) d0
  obtain ⟨_, _, -, -, sg⟩ := aux_sym_3836.aux_sym_5619
  obtain ⟨C, C0, aux_sym_10648⟩ := t.aux_sym_2804
  have eq := t.eqv
  rw [J.aux_sym_773] at sg aux_sym_10648 eq
  have h : aux_sym_9860 D (Γ ⊓ Γ₁) p (2 * b) 𝒥 fun y => aux_sym_9078.aux_sym_9136 (M * (3 * d)) (τ y) := ⟨by omega, fun y m e =>
      (mul_pos C0 (pow_pos (sg y m).1.2.det_pos b)).ne (by rw [← aux_sym_10648 y m, e]; simp), fun y m => (aux_sym_4919 y m).elim fun _ a => a.2.2.1,
    (Set.sep_eq_self_iff_mem_true.2 fun _ _ => aux_lem_29828 : D.aux_sym_179 ⊤ D.y₀ = D.X) ▸
      (aux_sym_10256 D ⊤ _ ⟨aux_sym_4150, fun _ _ _ _ => trivial, fun _ _ => aux_lem_29828⟩).2.2.2.2.2.2.2.1,
    (aux_sym_8874 D r τ B q p b 𝒥 s aux_sym_3836 t).1 _ d0, fun γ a y m => by
      obtain ⟨δ, d1, d2⟩ := u γ a.2
      have cg : ∀ N c : ℕ, 6 * (M * (3 * d)) ^ 2 = N * c → aux_sym_9078.AuxNs1940 N δ.1 1 := fun N c e i j =>
        (Int.natCast_dvd_natCast.2 ⟨c, e⟩).trans (d1 i j)
      obtain ⟨σ, -, e⟩ := ((a2 _ _ _ lv).1 δ).1 (mu' δ (cg _ 3 (by ring))) _ (sg y m).1
      refine ⟨σ, by rw [d2 y m, e], ?_⟩
      rw [aux_sym_9404 δ σ _ (sg y m).1 (mu δ (cg _ (27 * d ^ 2) (by ring))) (funext fun i => by
        rw [← hj, e, Pi.smul_apply, hj, Pi.smul_apply])]
      exact eq γ (L.1 a.1) δ (cg _ (2 * (M * (3 * d)) ^ 2) (by ring)) (by simp) d2 y m⟩
  have hz : ∀ T y, aux_sym_5458 D T y → aux_sym_5955 D τ M b 𝒥 y ≠ 0 ∧ AuxNs173 ((((B + T + 2) ^ c₁ + 3 * d + 2) ^ aux_sym_1771 : ℕ)) (aux_sym_9078.aux_sym_9136 (M * (3 * d)) (τ y)) :=
    fun T y x => by
    obtain ⟨n0, w, aux_sym_6643, aux_sym_3055⟩ := fr 1 (one_mem _) T y x
    rw [aux_sym_10665.P.aux_sym_324] at n0 aux_sym_3055
    have n1 : aux_sym_5955 D τ M b 𝒥 y ≠ 0 := fun z => n0 (by rw [z, smul_zero]; exact Sum.elim_zero_zero)
    obtain ⟨v, aux_sym_6589⟩ := IsAlgClosed.exists_pow_nat_eq (w * 𝒥 y) h.n0
    refine ⟨n1, ?_⟩
    have := (aux_sym_5344 _ (sg y x.1.1).1 _ (3 * d) (by positivity) d0 ⟨fun z => n1 (funext fun i => by simp [aux_sym_5955, z, aux_sym_3389.ne']), v,
      fun z => mul_ne_zero aux_sym_6643 (h.aux_sym_3336 y x.1.1) (by rw [← aux_sym_6589, z, zero_pow h.n0.ne']), fun i => aux_lem_31490 (β := (B + T + 2) ^ c₁)
        (by rw [mul_pow, aux_sym_6589, mul_assoc]; exact aux_sym_3055 (.inl i)) h.n0 (by positivity)⟩).1
    exact_mod_cast this
  have aux_sym_3795 : ∀ y i, aux_sym_5955 D τ M b 𝒥 y i = 𝒥 y * aux_sym_9078.aux_sym_9136 (M * (3 * d)) (τ y) (j i) ^ (2 * b) := fun y i => by rw [hj, aux_sym_5955]
  have h_step_21435 : Fintype.card (aux_sym_9078.aux_sym_6119 g (M * (3 * d))) = (M * (3 * d)) ^ Fintype.card (aux_sym_9078.aux_sym_6975 g) := by rw [Fintype.card_fun, Fintype.card_fin]
  unfold AuxNs223 at fr
  unfold AuxNs2654
  rw [J.aux_sym_773]
  generalize aux_sym_5955 D τ M b 𝒥 = θ at hz aux_sym_3795 fr ⊢
  obtain ⟨z, e⟩ : ∃ z : aux_sym_3583 D.n ℝ → _, ∀ y, aux_sym_9078.aux_sym_9136 (M * (3 * d)) (τ y) = z y := ⟨_, fun _ => rfl⟩
  simp only [e] at h hz aux_sym_3795 aux_sym_4919 so'
  obtain ⟨W, hW⟩ : ∃ W, W = B + k + 2 := ⟨_, rfl⟩
  obtain ⟨p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726, aux_sym_8279, aux_sym_9678, aux_sym_9482, h_step_15049, h_step_6081, p11⟩ := pb W (by omega)
  have en : aux_decl_190 D ≤ n := ((Nat.div_le_self _ _).trans (rank_le_width _)).trans hn
  have hc : aux_sym_6769 (aux_decl_190 D) ≤ cr := hr ⟨⟨_, Nat.lt_succ_of_le en⟩, rfl⟩
  have aux_sym_4404 : d ≤ W := by omega
  have L₂ : AuxNs5727 D (Γ ⊓ Γ₁) (W ^ a₁) := ⟨inf_le_left.trans L.1, Nat.pos_of_ne_zero (Subgroup.relIndex_inf_ne_zero L.2.1.ne' L₁.2.1.ne'),
    Subgroup.relIndex_inf_le.trans (le_trans (Nat.mul_le_mul (L.2.2.trans (by omega)) (L₁.2.2.trans (Nat.pow_le_pow_left (by
      have : 6 * (M * (3 * d)) ^ 2 ≤ 6 * (M * (3 * W)) ^ 2 := by gcongr
      omega) _))) p1)⟩
  have aux_sym_10448 : ∀ Q ≤ W ^ a₄, aux_sym_10453 D.X 1 z (aux_decl_190 D) (W ^ a₂) Q (W ^ a₆ : ℕ) := fun Q hQ => h.aux_sym_10448 (S := {y | aux_sym_5458 D (W ^ a₅) y})
    (fun j N f f1 f2 => (aux_sym_9439 D ι B _ _ _ N f s hn aux_sym_10091 L₂ f1 f2).trans (le_trans (by
      rw [mul_assoc _ (p ^ n)]
      refine Nat.mul_le_mul (by gcongr; omega) ((Nat.pow_le_pow_left (show _ ≤ p * (j + 1) by rw [mul_add]; omega) _).trans ?_)
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right p0 en)) (Nat.mul_le_mul_right _ p2)))
    (fun y x => ⟨x.1.1, of_complex_lem_275 (hz _ y x).2 (Nat.cast_le.2 (le_trans (by
      have : B + W ^ a₅ + 2 ≤ W + W ^ a₅ := by omega
      gcongr) aux_sym_8279))⟩)
    fun j l f f1 f2 => aux_sym_4091 D B hn s aux_sym_10091.2.2.2.2.1 _ _ _ f L₂ f1 fun y x => f2 y (aux_sym_6529.aux_sym_7990.aux_lem_29261 x (le_trans
      (Nat.pow_le_pow_left (by have := Nat.mul_le_mul_left p (l.trans hQ); omega) _) aux_sym_7726))
  have aux_sym_4257 := (Nat.pow_le_pow_right (by omega) hc).trans aux_sym_838
  obtain ⟨δ, m, 𝒟, e1, e2, aux_sym_7858⟩ := h_step_23346 (aux_decl_190 D) _ _ D.X z _ _ (Nat.cast_nonneg _) (aux_sym_10448 _ (by omega)) aux_sym_4919
  have h_step_52365 : δ ≤ W ^ a₃ := by omega
  have aux_sym_6175 : k ≤ W := by omega
  have h_step_29649 : Fintype.card (aux_sym_9078.aux_sym_6119 g (M * (3 * d))) ≤ W ^ a₇ := h_step_21435 ▸ le_trans (by gcongr) aux_sym_9678
  obtain ⟨N, n1, ψ, r1, r2, aux_sym_1252⟩ := h.gen (k := k) (ρ := W ^ a₉) (β := (W ^ a₈ : ℕ)) (β' := (W ^ a₀ : ℕ)) (aux_sym_10448 _ le_rfl) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (le_trans (by gcongr) ((Nat.le_add_left _ _).trans aux_sym_2364)) (fun j => (card_of_coeff_lem (aux_sym_7858 j).1 (aux_sym_7858 j).2.1).mono (by
      have := le_trans (Nat.add_le_add (Nat.mul_le_mul h_step_29649 h_step_52365) ((Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_left h_step_29649 _) _) _) _).trans (Nat.pow_le_pow_right (by omega) hc))) aux_sym_9482
      exact_mod_cast this)) e2
    (le_trans (by gcongr <;> omega) h_step_15049) (by exact_mod_cast (Nat.le_add_right _ _).trans h_step_6081)
    (by exact_mod_cast (Nat.le_add_left _ _).trans h_step_6081) fun f g φ => aux_sym_3011 D _ _ _ _ f g φ s (J.aux_sym_7269 g₀ aux_sym_10091) L₂
  obtain ⟨φ, f1, f2⟩ := aux_decl_44 (z := θ) cn h_step_5116 L.1 L₂ r1 fun f hf => by
    obtain ⟨aux_sym_7635, i, P, Q, aux_sym_4725, aux_sym_5959, aux_sym_6145, aux_sym_8537⟩ := so' k f hf
    exact r2 f (aux_iff_lem_1079.1 hf).1 i Q aux_sym_5959 aux_sym_6145 fun j => (aux_sym_7858 j).2.2 _ _ i P Q aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145 aux_sym_8537
  refine ⟨N, hW ▸ n1.trans ((Nat.le_add_right _ _).trans p11), φ, f1, fun T y _ x => of_complex_lem_275 (f2 y x.1.1 _ _ (by positivity)
    (hz T y x).1 fun γ a => ⟨(hz T _ (aux_lem_17380 (L.1 a) x)).1, ?_, fr γ a T y x⟩) (show ((W ^ a₁ : ℕ) + (W ^ a₁ : ℕ) * ((W ^ a₀ : ℕ) +
      (2 * b : ℕ) * (k + δ) * (((B + T + 2) ^ c₁ + 3 * d + 2) ^ aux_sym_1771 : ℕ) + k * (B + T + 2) ^ c₁) : ℝ) ≤ _ from ?_)⟩
  · have x' := aux_lem_17380 (L.1 a) x
    obtain ⟨-, w, aux_sym_6643, aux_sym_3055⟩ := aux_sym_1252 _ x'.1.1 _ (hz T _ x').2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hz T _ x').1
    refine ⟨fun e => pow_ne_zero k hi (congrFun e (.inl i)), w, aux_sym_6643, ?_⟩
    rintro (i | i)
    exacts [by rw [Sum.elim_inl, aux_sym_3795]; exact aux_sym_3055 (.inl (j i)), aux_sym_3055 (.inr i)]
  · have aux_sym_9435 : W ≤ B + T + k + 2 := by omega
    have aux_sym_5670 : B + T + 2 ≤ B + T + k + 2 := by omega
    have aux_sym_1518 := aux_sym_4404.trans aux_sym_9435
    have aux_sym_8336 := aux_sym_6175.trans aux_sym_9435
    have aux_sym_3077 := h_step_52365.trans (Nat.pow_le_pow_left aux_sym_9435 a₃)
    exact_mod_cast le_trans (by gcongr)     ((Nat.le_add_left _ _).trans (pb (B + T + k + 2) (by omega)).2.2.2.2.2.2.2.2.2.2)

end aux_sym_6671.aux_sym_10278.AuxNs5612
