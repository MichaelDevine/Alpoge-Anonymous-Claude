import Proofs.Matrix.MatrixSubmoduleLinearMap108
import Proofs.Matrix.MatrixLinearMapRingHomNonempty
import Proofs.Matrix.MatrixFinrankSubmoduleIff5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.R
open Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.E aux_sym_6671.LT aux_sym_6671.LT.M
open NormedSpace (exp)
open aux_sym_10278 (aux_sym_9701)
open Lie (Ab aux_decl_482 aux_sym_3590)
variable {n : ℕ} (L : MatrixSumStruct n) {ι : Type} [Fintype ι] [DecidableEq ι] (R : aux_sym_3583 n ℂ →ₗ[ℂ] Matrix ι ι ℂ) (S : Submodule ℂ (aux_sym_3583 n ℂ))

def AuxNs677 : Prop := ∀ a ∈ S, ∀ b ∈ S, R (aux_sym_1028 L a b) = R a * R b - R b * R a
def aux_sym_6157 (y : aux_sym_3583 n ℝ) : Prop := ∀ σ : ℂ ≃+* ℂ, ∃ X, X * X = -1 ∧ ∀ b ∈ S, X * R b - R b * X = (2 * I) • R (aux_sym_1028 L (σ ∘ (-I • aux_sym_135 y)) b)
variable {L R S}
attribute [local instance 100] LieRing.ofAssociativeRing in
theorem aux_lem_29567 {r J E} {A : Matrix (Fin r) (Fin r) ℤ} (P : Lie.AuxNs2409 L J E A ⊤) (aux_sym_5952 : J ∈ aux_sym_8060 L) (cm : aux_sym_3590 E) (z : J ≠ 0) (h : AuxNs677 L R (aux_sym_13 ⊤))
    (d : R ≠ 0) (t : aux_sym_6157 L R (aux_sym_13 ⊤) J) : Ab A (Set.range P.μ) := by
  have lie : ∀ x y, ⁅R x, R y⁆ = R (ad L ℂ x *ᵥ y) := fun x y => (h x (Top.U.aux_lem_7321 x) y (Top.U.aux_lem_7321 y)).symm
  obtain ⟨σ, i₀, n0⟩ : ∃ (σ : ℂ ≃+* ℂ) (i : _), R (σ ∘ P.e i) ≠ 0 := by
    by_contra! k
    exact d (LinearMap.ext (aux_sym_4373.gen P (LinearMap.ker R) (fun x (u : R x = 0) y _ => (lie x y).symm.trans (by rw [u, zero_lie])) k))
  have aux_sym_1168 : AuxNs297 A (fun i => R (σ ∘ P.e i)) fun i => R (σ ∘ P.f i) :=
    have r := (aux_sym_4373.aux_sym_1168 P cm σ).2
    ⟨fun i j => by rw [lie, lie, ← map_zsmul]; exact congrArg R (r.he i j), fun i j => by
      rw [lie, lie, ← map_zsmul]; exact congrArg R (r.hf i j), fun i j d => by rw [lie, ← R.map_zero]; exact congrArg R (r.aux_sym_2110 i j d)⟩
  have ne : ∀ i, R (σ ∘ P.e i) ≠ 0 := fun i => (P.aux_sym_1814.1.con {i | R (σ ∘ P.e i) ≠ 0} ⟨i₀, n0⟩ fun i u j v w =>
    smul_ne_zero (Int.cast_ne_zero.2 v) u ((Int.cast_smul_eq_zsmul ℂ _ _).trans ((aux_sym_1168.he i j).symm.trans
      (by simp only [w, zero_lie])))).ge (Set.mem_univ i)
  obtain ⟨l, aux_sym_7933, v, v0, q⟩ := aux_sym_1168.wt (V := ι → ℂ) P.aux_sym_1814.1.two ne i₀ fun q =>
    n0 (ext_of_mulVec_single fun i => (LinearMap.congr_fun q _).trans (zero_mulVec _).symm)
  have aux_sym_8248 : ∀ τ, Lie.AuxNs21 A l (P.μ τ) := fun τ => by
    obtain ⟨x, sq, e⟩ := t (τ.symm.trans σ)
    have aux_sym_3354 : ∀ (y : aux_sym_3583 n ℂ) (m : ℤ), ad L ℂ (aux_sym_135 J) *ᵥ τ ∘ y = (I * m) • τ ∘ y → ⁅x, R (σ ∘ y)⁆ = (m * (2 * I)) • R (σ ∘ y) :=
      fun y m u => (e _ (Top.U.aux_lem_7321 _)).trans (by
        rw [show σ ∘ y = τ.symm.trans σ ∘ τ ∘ y from congrArg (σ ∘ ·) (aux_sym_2848 τ y).symm, aux_sym_1028, ← complex_eq_lem_65, aux_sym_8511, smul_mulVec, u, smul_smul,
          aux_sym_3502, map_smul, smul_smul, show -I * (I * m) = m by rw [← mul_assoc, neg_mul, I_mul_I]; ring, map_intCast, mul_comm])
    have a := fun i => And.intro (aux_sym_3354 _ _ (P.aux_sym_4448 τ i)) ((aux_sym_3354 _ (-P.μ τ i) (by simpa using aux_sym_4373.aux_sym_106 P cm τ i)).trans
      (congrArg (· • _) (by push_cast; ring : _ = -(P.μ τ i * (2 * I)))))
    obtain ⟨c, w⟩ := AuxNs4342.z (A := A) a v0 q
    have k : ∀ m, aux_decl_482 A l m → AuxNs4342 (ι → ℂ) x c A _ _ (P.μ τ) l m := fun m o => by
      induction o with
      | z => exact w
      | s m i _ ih => exact ih.s aux_sym_1168 P.aux_sym_1814.1.two ne a i
    exact fun m m' o o' => (k m o).aux_sym_105 (fun w => (mulVec_mulVec _ _ _).trans (by rw [sq, neg_mulVec, one_mulVec])) (k m' o')
  obtain ⟨τ, u⟩ := Top.U.aux_ne_zero_lem_798 P aux_sym_5952 z
  exact ⟨l, ⟨aux_sym_7933, aux_lem_28087 P.aux_sym_1814.1 u (aux_sym_8248 τ)⟩, Set.forall_mem_range.2 aux_sym_8248⟩
theorem matrix_linear_map_ne_zero_lem_2 (aux_sym_5355 : Lie.auxDef_229) {𝔰 : Type} [LieRing 𝔰] [LieAlgebra ℂ 𝔰] [FiniteDimensional ℂ 𝔰] [LieAlgebra.IsSimple ℂ 𝔰]
    {H : LieSubalgebra ℂ 𝔰} {r : ℕ} (b : LieAlgebra.Basis (Fin r) H) {𝓥} (a : Ab b.A 𝓥) : ∃ (s : Finset (Fin r → ℤ))
    (ρ : 𝔰 →ₗ[ℂ] Matrix s s ℂ), ρ ≠ 0 ∧ (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧ ∀ x : H, ∀ μ ∈ 𝓥, AuxNs4034 b x μ →
      ∃ X, X * X = -1 ∧ ∀ y, X * ρ y - ρ y * X = (2 * I) • ρ ⁅x.1, y⁆ := by
  obtain ⟨ϖ, w, a⟩ := a
  obtain ⟨s, ρ, s1, s2, aux_sym_7098⟩ := aux_sym_5355 𝔰 H r b ϖ w
  refine ⟨s, ρ, fun z => w.1 (funext fun i => by_contra fun d => ?_), s2, fun x μ m v => ?_⟩
  · have k : ∀ m m' : s, m'.1 ≠ m.1 + Pi.single i 1 := fun m m' e => by simpa [z, e] using congrFun₂ (aux_sym_7098 i).1 m m'
    have := abs_le.1 (aux_le_lem_8180 w.2 i)
    have o := (s1 _).2 (.s 0 i .z)
    rw [Pi.zero_apply] at d
    obtain e | e : ϖ i = 1 ∨ ϖ i = -1 := by omega
    exacts [k ⟨0, (s1 0).2 .z⟩ ⟨_, o⟩ (by simp [e]), k ⟨_, o⟩ ⟨0, (s1 0).2 .z⟩ (by simp [e, Pi.single_neg])]
  obtain ⟨k, hk⟩ := aux_eq_lem_9399 (ν := fun m : s => m.1 ⬝ᵥ μ) fun p q => sub_dotProduct p.1 q.1 μ ▸ a μ m _ _ ((s1 _).1 p.2) ((s1 _).1 q.2)
  refine ⟨diagonal fun m => I * (2 * k + 1 - 2 * (m.1 ⬝ᵥ μ : ℤ)), ?_, fun y => ?_⟩
  · rw [diagonal_mul_diagonal, ← diagonal_one, diagonal_neg]
    exact congrArg _ (funext fun m => by rcases hk m with e | e <;> rw [e] <;> push_cast <;> linear_combination I_mul_I)
  have := (aux_sym_8442.aux_sym_2110 (b' := b) (f := LieHom.id) (x := x.1) (z := x) fun _ => rfl)
  simp only [LieHom.id_apply, v _] at this
  induction b.span_ef.ge (LieSubalgebra.mem_top y) using LieSubalgebra.lieSpan_induction with
  | zero => simp
  | add _ _ _ _ u v => rw [lie_add, map_add, map_add, smul_add, ← u, ← v]; noncomm_ring
  | smul _ _ _ u => rw [lie_smul, map_smul, map_smul, smul_comm, ← u, mul_smul_comm, smul_mul_assoc, smul_sub]
  | lie _ _ _ _ u v =>
    rw [leibniz_lie, map_add, s2 _ ⁅_, _⁆, s2 ⁅_, _⁆, smul_add, smul_sub, smul_sub, ← smul_mul_assoc, ← mul_smul_comm, ← mul_smul_comm,
      ← smul_mul_assoc, ← u, ← v, s2]
    noncomm_ring
  | mem y u =>
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := u <;> ext m m' <;>
      simp only [this, map_smul, aux_sym_7098, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, transpose_apply, of_apply,
        smul_eq_mul] <;> split_ifs with e <;> simp [e] <;> ring

variable {D : AuxStruct54} {R : aux_sym_3583 D.n ℂ →ₗ[ℂ] Matrix ι ι ℂ} {U V : aux_sym_5898 D.n} {x y Y : aux_sym_3583 D.n ℝ}
theorem exp_mem_lem_25 (s : D.Sub V) (m : Y ∈ aux_sym_4713 V) (u : y ∈ aux_sym_4713 V) : exp (ad D.L ℝ Y) *ᵥ y ∈ aux_sym_4713 V :=
  sub_add_cancel (_ *ᵥ y) y ▸ add_mem (aux_sym_8566.aux_lem_6415 (aux_lem_13239 s Y m) (aux_lem_13239 s Y m y u)) u
open scoped Matrix.Norms.Operator in
theorem exp_eq_lem_6 (s : D.Sub V) (m : Y ∈ aux_sym_4713 V) (h : AuxNs677 D.L R (aux_sym_13 V)) : ∃ G G', G' * G = 1 ∧
    ∀ b ∈ aux_sym_13 V, G' * R ((exp (ad D.L ℝ Y)).map ofReal *ᵥ b) * G = R b := by
  have k : ∀ G G' A, (∀ b ∈ V, G' * R (A *ᵥ aux_sym_5937 D.n b) * G = R (aux_sym_5937 D.n b)) → ∀ b ∈ aux_sym_13 V, G' * R (A *ᵥ b) * G = R b := fun G G' A =>
    (aux_lem_4604 (S := LinearMap.eqLocus ((LinearMap.mulLeftRight ℂ (G', G)).comp (R.comp A.mulVecLin)) R)).2
  refine ⟨exp (R (aux_sym_135 Y)), exp (-R (aux_sym_135 Y)), aux_lem_1707 ℝ _, k _ _ _ fun b u => ?_⟩
  let Φ : aux_sym_5046 D.n ℝ →ₗ[ℝ] Matrix ι ι ℂ := (R.restrictScalars ℝ).comp ((ofRealCLM.toLinearMap.compLeft _).comp
    ((mulVecBilin ℝ ℝ).flip (aux_sym_8218 b)))
  have e : ∀ A, Φ A = R (aux_sym_135 (A *ᵥ aux_sym_8218 b)) := fun _ => rfl
  have := aux_sym_1089 (R (aux_sym_135 Y)) (φ := fun t : ℝ => Φ (exp (t • ad D.L ℝ Y))) fun t =>
    (Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' _ t)).congr_deriv ((e _).trans (by
      rw [e, ← mulVec_mulVec, eq_of_matrix_lem_759, ← complex_eq_lem_106, ← aux_sym_8511]
      exact h _ (aux_sym_3800 m) _ (aux_sym_3800 (exp_mem_lem_25 s (Submodule.smul_mem _ t m) (aux_sym_7515 u)))))
  rw [aux_eq_lem_16066, ← eq_of_matrix_lem_759]
  simp only [e, one_smul, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  exact this
theorem aux_sym_6157.move (a : D.aux_sym_7570 V y) (m : x ∈ D.aux_sym_179 V y) (h : AuxNs677 D.L R (aux_sym_13 V)) (t : aux_sym_6157 D.L R (aux_sym_13 V) x) : aux_sym_6157 D.L R (aux_sym_13 V) y := fun σ => by
  obtain ⟨Y, o, rfl⟩ := (aux_sym_8566.aux_lem_19315 D V y (aux_lem_4423 a) x).1 m
  obtain ⟨X, sq, e⟩ := t σ
  obtain ⟨G, G', g1, g2⟩ : ∃ G G', G' * G = 1 ∧ ∀ b ∈ aux_sym_13 V, G' * R (σ ∘ ((exp (ad D.L ℝ Y)).map ofReal *ᵥ b)) * G = R (σ ∘ b) := by
    let φ : Matrix ι ι ℂ ≃+* Matrix ι ι ℂ := σ.mapMatrix
    obtain ⟨G, G', g1, g2⟩ := exp_eq_lem_6 (R := ⟨⟨fun b => φ.symm (R (σ ∘ b)), fun b c => by
      rw [← map_add, ← map_add]; exact congrArg (fun z => φ.symm (R z)) (funext fun _ => map_add σ _ _)⟩, fun c b =>
      show φ.symm (R (σ ∘ (c • b))) = c • φ.symm (R (σ ∘ b)) by rw [aux_sym_3502, map_smul]; ext; simp [φ]⟩)
      a.2.1 o fun b u c v => show φ.symm _ = φ.symm _ * φ.symm _ - φ.symm _ * φ.symm _ by
        rw [aux_sym_1028, complex_eq_lem_65, h _ (aux_mem_lem_1145 σ u) _ (aux_mem_lem_1145 σ v), map_sub, map_mul, map_mul]
    exact ⟨φ G, φ G', by rw [← map_mul, g1, map_one], fun b u => by simpa using congrArg φ (g2 b u)⟩
  have aux_sym_8244 := mul_eq_one_comm.1 g1
  refine ⟨G' * X * G, by rw [← g1]; linear_combination (norm := noncomm_ring) G' * X * aux_sym_8244 * X * G + G' * sq * G,
    of_complex_lem_519 σ fun b u => ?_⟩
  replace u : b ∈ aux_sym_13 V := aux_sym_2848 σ b ▸ aux_mem_lem_1145 σ.symm u
  have k := e _ (aux_mem_lem_1145 σ (aux_lem_7480 (A := (exp (ad D.L ℝ Y)).map ofReal) (fun c v => by
    rw [aux_eq_lem_16066, ← eq_of_matrix_lem_759]; exact aux_sym_3800 (exp_mem_lem_25 a.2.1 o (aux_sym_7515 v))) b u))
  have l : Matrix.map _ ofReal * Matrix.map _ ofReal = Matrix.map _ ofReal * Matrix.map _ ofReal := (Matrix.map_mul
    (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) (exp_lem_16 (L := D.L) Y y)).trans (Matrix.map_mul (f := ofRealHom)))
  rw [aux_sym_1028, ← complex_eq_lem_65, aux_sym_8511, smul_mulVec, complex_eq_lem_106, mulVec_mulVec, ← l, ← mulVec_mulVec, ← mulVec_smul] at k
  rw [aux_sym_1028, ← complex_eq_lem_65, ← g2 b u, ← g2 _ (aux_mem_lem_556 a.2.1 _ (Submodule.smul_mem _ _ (aux_sym_3800 a.2.2)) b u), ← smul_mul_assoc, ← mul_smul_comm,
    aux_sym_1028, aux_sym_8511, smul_mulVec, complex_eq_lem_106, show (2 * I) • R _ = _ from k.symm]
  generalize R _ = Z
  linear_combination (norm := noncomm_ring) G' * X * aux_sym_8244 * Z * G - G' * Z * aux_sym_8244 * X * G
theorem aux_le_lem_4004 (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) : ∀ U, D.AuxNs458 U y → U ≤ D.aux_decl_364 y → ¬ U ≤ V → ∃ U' ≤ U, aux_sym_10920 D y U' ∧ ¬ U' ≤ V :=
  fun U => by
    induction U using WellFoundedLT.induction with | _ U ih =>
    intro t l d
    obtain ⟨A, B, a1, a2, -, rfl, aux_sym_6135⟩ := split aux_sym_10256 aux_sym_5791 aux_sym_5655 t l fun e => d (e.le.trans bot_le)
    by_cases c : A ≤ V
    · exact (ih B aux_sym_6135 a2 (aux_sym_6135.le.trans l) fun e => d (sup_le c e)).imp fun _ u => ⟨u.1.trans aux_sym_6135.le, u.2⟩
    · exact ⟨A, le_sup_left, a1, c⟩
theorem aux_lem_9788 {S : aux_sym_10109} (X : Ext S) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (on : aux_sym_2281.auxDef_3747) (e : AuxNs5436 D U y) (l : U ≤ V)
    (h : AuxNs677 D.L R (aux_sym_13 V)) (t : aux_sym_6157 D.L R (aux_sym_13 V) y) : ∀ a ∈ aux_sym_13 U, R a = 0 := by
  refine (aux_lem_4604 (S := LinearMap.ker R)).2 (by_contra fun d => ?_)
  obtain ⟨U', u1, aux_sym_8753, aux_sym_10939⟩ := aux_le_lem_4004 aux_sym_10256 aux_sym_5791 aux_sym_5655 (V := ((LinearMap.ker R).restrictScalars ℚ).comap (aux_sym_5937 D.n)) U e.1 e.2.1 d
  obtain ⟨D₁, φ, s, em, f1, f2, -⟩ := X.aux_sym_10991.2.2.1 D U' y aux_sym_8753
  obtain rfl := Top.AuxNs5526.aux_eq_lem_6078 f1
  have o := aux_sym_8566.aux_lem_1043 (D := D₁) (mem_connectedComponentIn D₁.mem)
  rw [aux_sym_6328, Matrix.sub_mul, sub_eq_zero, Lie.aux_sym_833, ← Top.AuxNs5526.aux_eq_lem_1586 em.2, ← Top.AuxNs5526.aux_eq_lem_14906] at f2
  have w : aux_sym_4500 D₁ D ⊤ (aux_sym_3395 φ) D₁.y₀ y := ⟨e.1.1.1, fun a _ => ⟨fun b _ => by
    rw [mulVec_mulVec, mulVec_mulVec, Top.AuxNs5526.aux_eq_lem_1586 em.2], by rw [← eq_of_matrix_lem_481, mulVec_mulVec, mulVec_mulVec, f2]⟩⟩
  have c1 : ∀ a b, aux_sym_9701 (aux_sym_3395 φ) *ᵥ aux_sym_1028 D₁.L a b = aux_sym_1028 D.L (aux_sym_9701 (aux_sym_3395 φ) *ᵥ a) (aux_sym_9701 (aux_sym_3395 φ) *ᵥ b) := fun a b => by
    rw [show aux_sym_9701 (aux_sym_3395 φ) = φ.map Int.cast from Matrix.ext fun _ _ => Rat.cast_intCast _, aux_sym_1028, aux_sym_1028, mulVec_mulVec b, mulVec_mulVec b,
      Top.AuxNs5526.aux_eq_lem_1586 em.2]
  have c2 : ∀ a ∈ aux_sym_13 ⊤, aux_sym_9701 (aux_sym_3395 φ) *ᵥ a ∈ aux_sym_13 V := aux_lem_7480 fun a _ => eq_of_matrix_lem_336 _ a ▸ aux_lem_15541 (l (u1 ⟨a, trivial, rfl⟩))
  have h' : AuxNs677 D₁.L (R.comp (aux_sym_9701 (aux_sym_3395 φ)).mulVecLin) (aux_sym_13 ⊤) := fun a u b v => (congrArg R (c1 a b)).trans (h _ (c2 a u) _ (c2 b v))
  have t' : aux_sym_6157 D₁.L (R.comp (aux_sym_9701 (aux_sym_3395 φ)).mulVecLin) (aux_sym_13 ⊤) D₁.y₀ := fun σ => (t σ).imp fun X k => ⟨k.1, of_complex_lem_519 σ fun b u =>
    (k.2 _ (c2 _ u)).trans (congrArg (fun z => (2 * I) • R z) (by
      have := congrArg (·.map ofRealHom) f2
      simp only [Matrix.map_mul] at this
      rw [mulVecLin_apply, aux_sym_1028, aux_sym_1028, ← complex_eq_lem_65, ← eq_of_matrix_lem_406 σ, ← aux_eq_lem_12904, ← aux_eq_lem_12904, ← complex_eq_lem_65, aux_sym_8511, aux_sym_8511, smul_mulVec, smul_mulVec,
        mulVec_smul, mulVec_mulVec, mulVec_mulVec, complex_eq_lem_106, complex_eq_lem_106]
      exact congrArg (fun A => σ ∘ (-I • A *ᵥ b)) this))⟩
  obtain ⟨J, aux_sym_7167, E, r, A, cm, P, -⟩ := X.lie.1 _ _ _ D₁.mem ⟨Nat.pos_of_ne_zero fun e => s.1 (funext fun i => (Fin.cast e i).elim0), s.2⟩
  obtain ⟨g, m, ⟨C⟩⟩ := (X.lie.2.1 _ _ J (aux_sym_122.aux_sym_4841 aux_sym_7167) E r A P cm).1 (or_iff_not_imp_left.2 fun z => aux_lem_29567 P (aux_sym_122.aux_sym_4841 aux_sym_7167) cm z h'
    (fun k => aux_sym_10939 (Submodule.map_le_iff_le_comap.2 fun a _ => (congrArg R (eq_of_matrix_lem_336 _ a).symm).trans (LinearMap.congr_fun k _)))
    (t'.move ⟨aux_sym_7167, o.2.1, aux_lem_29828⟩ ⟨o.1, aux_lem_29828⟩ h'))
  obtain ⟨β, aux_sym_8407, aux_sym_6691⟩ := w.symm o fun a _ k => ((s.2 (LinearMap.ker (aux_sym_3395 φ).mulVecLin) fun b c (v : _ *ᵥ c = 0) =>
    ((w.2 b trivial).1 c trivial).trans (by rw [v, mulVec_zero])).resolve_right fun z => aux_sym_8753.1.2 (by
      rw [LinearMap.ker_eq_top.1 z, Submodule.map_zero])).le k
  exact (aux_iff_lem_1000.1 e).2.2 _ u1 aux_sym_8753.1.2 aux_sym_8753.1.1 (aux_sym_6691.aux_decl_139 (U' := ⊤) (aux_lem_22471 fun a _ k => by
    rw [(aux_sym_8407 a trivial).symm.trans k, map_zero]) (fun _ _ => trivial) (aux_lem_32513 on C ((connectedComponentIn_eq aux_sym_7167).le o.1)))

end aux_sym_6671.aux_sym_2639.R
