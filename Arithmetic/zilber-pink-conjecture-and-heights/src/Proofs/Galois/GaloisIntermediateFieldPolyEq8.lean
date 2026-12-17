import Proofs.MvPolynomial.MvpolyPolyMatrixLe19

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_6671.aux_sym_4354
open Matrix Polynomial Module LieAlgebra LieModule LieSubalgebra

variable {ι R k K : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field k] [Field K] {c : ι → Matrix ι ι ℤ}
variable {P P' A B g δ : Matrix ι ι k} {d : ι → k} {v : ι → k}
theorem aux_sym_3327 (P : Matrix ι ι R) (u : ι → R) : P *ᵥ u = ∑ j, u j • Pᵀ j := by ext; simp [mulVec, dotProduct, mul_comm]
theorem co (e : P * P' = 1) (h : A * P = P * diagonal d) {μ} (z : A *ᵥ v = μ • v) {i} (n : (P' *ᵥ v) i ≠ 0) : d i = μ := by
  have := congrFun (congrArg (P' *ᵥ ·) z) i
  simp only [mulVec_mulVec] at this
  rw [← mul_one A, ← e, ← mul_assoc, ← mul_assoc, aux_sym_4255 e h, ← mulVec_mulVec, mulVec_diagonal, mulVec_smul] at this
  exact mul_right_cancel₀ n this
theorem aux_sym_9011 (e : P * P' = 1) (h : A * P = P * diagonal d) {μ} (z : ∀ i, (P' *ᵥ v) i ≠ 0 → d i = μ) : A *ᵥ v = μ • v := by
  rw [← one_mulVec v, ← e, ← mulVec_mulVec, mulVec_mulVec, h, ← mulVec_mulVec, ← mulVec_smul]
  refine congrArg _ (funext fun i => (mulVec_diagonal _ _ i).trans ?_)
  by_cases n : (P' *ᵥ v) i = 0
  · simp [n]
  · rw [z i n]; rfl
theorem aux_eq_lem_14903 (e : P * P' = 1) (h : ∀ i, A *ᵥ Pᵀ i = B *ᵥ Pᵀ i) : A = B :=
  (IsUnit.of_mul_eq_one P' e).mul_right_cancel (Matrix.ext fun a i => congrFun (h i) a)
theorem aeval_eval_iff_of_poly_lem (e : P * P' = 1) (h : A * P = P * diagonal d) {p : k[X]} : aeval A p = 0 ↔ ∀ i, p.eval (d i) = 0 :=
  ⟨fun z i => (aux_sym_1389 e (aeval_eval_eq_of_poly_lem_11 h p)).1 (by rw [z, zero_mulVec]), fun z => aux_eq_lem_14903 e fun i => by rw [(aux_sym_1389 e (aeval_eval_eq_of_poly_lem_11 h p)).2 (z i), zero_mulVec]⟩
theorem aux_lem_3347 {p : k[X]} (s : p.Separable) (z : aeval A p = 0) : aux_sym_5784 A :=
  End.isSemisimple_of_squarefree_aeval_eq_zero s.squarefree ((aeval_algHom_apply toLinAlgEquiv' _ _).trans (by rw [z, map_zero]))
theorem aux_lem_10906 (e : P * P' = 1) (h : A * P = P * diagonal d) : aux_sym_5784 A := by
  classical
  exact aux_lem_3347 (separable_prod_X_sub_C_iff'.2 fun _ _ _ _ => id : (∏ μ ∈ Finset.univ.image d, (X - C μ)).Separable)
    ((aeval_eval_iff_of_poly_lem e h).2 fun i => by rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i)) (by simp))
theorem aux_sym_5784.aux_decl_255 (s : aux_sym_5784 A) {N : ℕ} (z : A ^ N *ᵥ v = 0) : A *ᵥ v = 0 := by
  simpa using End.mem_eigenspace_iff.1 ((s.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace 0).le
    ((End.mem_maxGenEigenspace _ 0 v).2 ⟨N, by rwa [zero_smul, sub_zero, ← toLin'_pow, toLin'_apply]⟩))
theorem finrank_le_of_submodule_lem_14 [Algebra K k] (U : Submodule K (ι → K)) : finrank k (ex k U) ≤ finrank K U := by
  let β := finBasis K U
  have l : ex k U ≤ .span k (Set.range fun j => algebraMap K k ∘ (β j).1) := aux_lem_7908 fun x m => by
    rw [show algebraMap K k ∘ x = ∑ j, β.repr ⟨x, m⟩ j • algebraMap K k ∘ (β j).1 by
      ext i
      refine (congrArg (algebraMap K k) (congrFun (congrArg Subtype.val (β.sum_repr ⟨x, m⟩)) i).symm).trans ?_
      simp [Algebra.smul_def, -Basis.sum_repr]]
    exact sum_mem fun j _ => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact (Submodule.finrank_mono l).trans ((finrank_range_le_card _).trans_eq (Fintype.card_fin _))
section
variable {U : Submodule k (ι → k)} {Ω : Set (Matrix ι ι k)}
def aux_sym_3361 (Ω : Set (Matrix ι ι k)) (S : Set (ι → k)) : Submodule k (ι → k) := .span k {v | ∃ ω ∈ Ω, ∃ x ∈ S, v = ω *ᵥ x}
theorem le_of_submodule_lem_47 {S} {W : Submodule k (ι → k)} (h : ∀ ω ∈ Ω, ∀ x ∈ S, ω *ᵥ x ∈ W) : aux_sym_3361 Ω S ≤ W :=
  Submodule.span_le.2 (by rintro _ ⟨ω, a, x, b, rfl⟩; exact h ω a x b)
theorem aeval_eq_of_poly_lem_33 (h : B * A = A * B) (p : k[X]) : B * aeval A p = aeval A p * B := by
  rw [aeval_eq_sum_range]; exact Commute.sum_right _ _ _ fun i _ => (Commute.pow_right h i).smul_right _
variable (sp : ⊤ ≤ aux_sym_3361 Ω U) (cm : ∀ ω ∈ Ω, ω * A = A * ω) (st : ∀ x ∈ U, A *ᵥ x ∈ U)
include st
theorem aeval_eq_of_poly_lem_14 (p : k[X]) (x : U) : aeval A p *ᵥ x.1 = (aeval (A.mulVecLin.restrict st) p x).1 := by
  have : ∀ m : ℕ, A ^ m *ᵥ x.1 = ((A.mulVecLin.restrict st ^ m) x).1 := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', pow_succ', ← mulVec_mulVec, ih]; rfl
  simp [aeval_eq_sum_range, sum_mulVec, smul_mulVec, this]
include sp cm
theorem aux_decl_558 : ∃ f : k[X], f.Monic ∧ f.natDegree = finrank k U ∧ aeval A f = 0 :=
  ⟨_, (A.mulVecLin.restrict st).charpoly_monic, LinearMap.charpoly_natDegree _, ext_iff_mulVec.2 fun v => (le_of_submodule_lem_47
    (W := LinearMap.ker (mulVecLin _)) (fun ω a x b => by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, ← aeval_eq_of_poly_lem_33 (cm ω a), ← mulVec_mulVec, aeval_eq_of_poly_lem_14 st _ ⟨x, b⟩,
        LinearMap.aeval_self_charpoly]
      exact mulVec_zero _) (sp trivial)).trans (zero_mulVec v).symm⟩
theorem aux_sym_1480 {N : ℕ} (z : A ^ N *ᵥ v = 0) : v ∈ aux_sym_3361 Ω {x | x ∈ U ∧ ∃ M : ℕ, A ^ M *ᵥ x = 0} := by
  obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ A.charpoly_monic.ne_zero 0
  generalize rootMultiplicity 0 A.charpoly = M at aux_sym_1323
  rw [C_0, sub_zero] at aux_sym_1323 aux_sym_1492
  obtain ⟨a, b, e⟩ := (irreducible_X.coprime_iff_not_dvd.2 aux_sym_1492).pow_left (m := N)
  have : aeval A (b * q) *ᵥ v = v := by
    have := congrArg (aeval A · *ᵥ v) e
    simpa [add_mulVec, ← mulVec_mulVec, z] using this
  rw [← this]
  refine le_of_submodule_lem_47 (W := Submodule.comap (mulVecLin _) (aux_sym_3361 Ω {x | x ∈ U ∧ ∃ M : ℕ, A ^ M *ᵥ x = 0})) (fun ω s x t => Submodule.subset_span ⟨ω, s, aeval A (b * q) *ᵥ x,
    ⟨aeval_eq_of_poly_lem_14 st _ ⟨x, t⟩ ▸ Subtype.prop _, M, ?_⟩, ?_⟩) (sp trivial)
  · rw [mulVec_mulVec, ← aeval_X_pow (R := k), ← map_mul, mul_left_comm, ← aux_sym_1323, map_mul, aeval_self_charpoly, mul_zero, zero_mulVec]
  · rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, aeval_eq_of_poly_lem_33 (cm ω s)]
end

variable (h : aux_sym_7591 c) [CharZero k] [CharZero K]
include h
theorem aux_sym_7591.aux_eq_lem_1350 (r : ∀ x, B * aux_sym_2498 c k x = aux_sym_2498 c k x * B) (x) : aux_sym_2498 c k (B *ᵥ x) = B * aux_sym_2498 c k x := ext_iff_mulVec.2 fun y => by
  rw [h.alt, mulVec_mulVec, ← r, ← mulVec_mulVec, ← mulVec_mulVec, h.alt k x, mulVec_neg]
theorem aux_sym_7591.aux_sym_211 (x y z : ι → R) : aux_sym_2498 c R x *ᵥ aux_sym_2498 c R y *ᵥ z = aux_sym_2498 c R (aux_sym_2498 c R x *ᵥ y) *ᵥ z + aux_sym_2498 c R y *ᵥ aux_sym_2498 c R x *ᵥ z := by
  rw [h.aux_sym_1028, sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_add_cancel]
theorem aux_sym_7591.aux_sym_5619 (S : k → Set (ι → k)) (sp : Submodule.span k (⋃ μ, S μ) = ⊤)
    (cm : ∀ μ ν, μ ≠ ν → ∀ u ∈ S μ, ∀ v ∈ S ν, aux_sym_2498 c k u *ᵥ v = 0) : ∃ (ω P P' : Matrix ι ι k) (d : ι → k), P * P' = 1 ∧
      (∀ i, Pᵀ i ∈ S (d i)) ∧ (∀ μ, ∀ v ∈ S μ, ω *ᵥ v = μ • v) ∧ ∀ x, ω * aux_sym_2498 c k x = aux_sym_2498 c k x * ω := by
  obtain ⟨P, P', e, m⟩ := aux_decl_33 sp
  choose d m using fun i => Set.mem_iUnion.1 (m i)
  obtain ⟨ω, f⟩ : ∃ ω, ∀ i, ω *ᵥ Pᵀ i = d i • Pᵀ i := ⟨P * diagonal d * P', (aux_lem_28346 _ _ _).1 (by rw [mul_assoc, mul_eq_one_comm.1 e, mul_one])⟩
  have a : ∀ l, aux_sym_2498 c k (Pᵀ l) * ω = d l • aux_sym_2498 c k (Pᵀ l) := fun l => aux_eq_lem_14903 e fun i => by
    rw [← mulVec_mulVec, f, mulVec_smul, smul_mulVec]
    exact (eq_or_ne (d l) (d i)).elim (fun p => by rw [p]) fun p => by rw [cm _ _ p _ (m l) _ (m i), smul_zero, smul_zero]
  have b : ∀ μ w, (∀ l, d l ≠ μ → aux_sym_2498 c k (Pᵀ l) *ᵥ w = 0) → ω *ᵥ w = μ • w := fun μ w p => sub_eq_zero.1 (h.inj _ (aux_eq_lem_14903 e fun l => by
    rw [zero_mulVec]
    refine h.aux_sym_2220 ?_
    rw [mulVec_sub, mulVec_mulVec, a, smul_mulVec, mulVec_smul, ← sub_smul]
    exact smul_eq_zero.2 ((eq_or_ne (d l) μ).imp sub_eq_zero.2 (p l))))
  refine ⟨ω, P, P', d, e, m, fun μ v p => b μ v fun l q => cm _ _ q _ (m l) _ p, fun x => ?_⟩
  rw [← one_mulVec x, ← e, ← mulVec_mulVec, aux_sym_3327, aux_eq_lem_6648, map_sum]
  refine Commute.sum_right _ _ _ fun l _ => ?_
  rw [map_smul]
  refine Commute.smul_right (((a l).trans (aux_eq_lem_14903 e fun i => ?_)).symm :) _
  rw [smul_mulVec, ← mulVec_mulVec]
  refine (b _ _ fun j q => (eq_or_ne (d l) (d i)).elim (fun p => ?_) fun p => by rw [cm _ _ p _ (m l) _ (m i), mulVec_zero]).symm
  rw [h.aux_sym_211, cm _ _ q _ (m j) _ (m l), cm _ _ (p ▸ q) _ (m j) _ (m i), aux_eq_lem_6648, map_zero, zero_mulVec, mulVec_zero, add_zero]
theorem aux_sym_7591.alg_hom_of_submodule_lem [Algebra K k] [IsAlgClosed k] {𝔱 : Submodule K (ι → K)} (aux_sym_1303 : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, aux_sym_2498 c K a *ᵥ b = 0)
    (aux_sym_9307 : ∀ x, (∀ a ∈ 𝔱, aux_sym_2498 c K a *ᵥ x ∈ 𝔱) → x ∈ 𝔱) {a} (m : a ∈ 𝔱) : aux_sym_5784 ((aux_sym_2498 c K a).map (algebraMap K k)) := by
  obtain ⟨P, P', d, e, f, -⟩ := h.aux_sym_9191 (ex k 𝔱) (h.aux_lem_7949 aux_sym_1303) fun x p => linear_map_iff_lem_8.2 fun φ => aux_sym_9307 _ fun a q => by
    rw [← eq_of_linear_map_lem_37, aux_eq_lem_10227]; exact linear_map_iff_lem_8.1 (p _ (aux_mem_lem_1857 q)) φ
  rw [aux_eq_lem_10227]; exact aux_lem_10906 e (f ⟨_, aux_mem_lem_1857 m⟩)
theorem aux_sym_7591.aux_iff_lem_662 {x v : aux_sym_8707 h K} : v ∈ engel K x ↔ ∃ M : ℕ, aux_sym_2498 c K x ^ M *ᵥ v = 0 :=
  (mem_engel_iff K x v).trans (exists_congr fun M => Eq.congr_left (LinearMap.congr_fun (toLin'_pow (aux_sym_2498 c K x) M).symm v))
theorem aux_sym_7591.aux_sym_2099 [Algebra K k] [IsAlgClosed k] {U : Submodule K (ι → K)} {Ω : Set (Matrix ι ι K)} (sp : ⊤ ≤ aux_sym_3361 Ω U)
    (cm : ∀ ω ∈ Ω, ∀ x, ω * aux_sym_2498 c K x = aux_sym_2498 c K x * ω) (sub : ∀ x ∈ U, ∀ y ∈ U, aux_sym_2498 c K x *ᵥ y ∈ U) {a}
    (s : aux_sym_5784 (aux_sym_2498 c K a)) (st : ∀ y ∈ U, aux_sym_2498 c K a *ᵥ y ∈ U) : ∃ x, (∀ y ∈ U, aux_sym_2498 c K x *ᵥ y ∈ U) ∧ aux_sym_2498 c K x *ᵥ a = 0 ∧
      aux_sym_5784 ((aux_sym_2498 c K x).map (algebraMap K k)) ∧ ∀ b b', aux_sym_2498 c K x *ᵥ b = 0 → aux_sym_2498 c K x *ᵥ b' = 0 → aux_sym_2498 c K b *ᵥ b' = 0 := by
  let U' : LieSubalgebra K (aux_sym_8707 h K) := ⟨U, fun a b => sub _ a _ b⟩
  let Z : LieSubalgebra K (aux_sym_8707 h K) := U'.normalizer ⊓ ⟨LinearMap.ker (aux_sym_2498 c K a).mulVecLin, fun {x y} p q =>
    (h.aux_sym_211 a x y).trans (by rw [show aux_sym_2498 c K a *ᵥ x = 0 from p, show aux_sym_2498 c K a *ᵥ y = 0 from q, aux_eq_lem_6648, map_zero, mulVec_zero, add_zero]; exact zero_mulVec _)⟩
  have aux_sym_7132 : a ∈ Z := ⟨(mem_normalizer_iff U' a).2 st, h.aux_lem_12035 a⟩
  obtain ⟨x, aux_sym_6084, aux_sym_6281⟩ : ∃ x ∈ Z, ∀ y ∈ Z, finrank K (engel K x) ≤ finrank K (engel K y) :=
    ⟨_, Function.argminOn_mem (fun x : aux_sym_8707 h K => finrank K (engel K x)) Z ⟨a, aux_sym_7132⟩, fun y p =>
      Function.argminOn_le (fun x : aux_sym_8707 h K => finrank K (engel K x)) _ p⟩
  have xU := (mem_normalizer_iff U' x).1 aux_sym_6084.1
  have xa : aux_sym_2498 c K x *ᵥ a = 0 := h.aux_sym_2220 aux_sym_6084.2
  have en := aux_sym_2886 Z aux_sym_6084 aux_sym_6281
  have aux_sym_10123 : ∀ v ∈ engel K x, aux_sym_2498 c K a *ᵥ v = 0 := fun v p =>
    (h.aux_iff_lem_662.1 (en a aux_sym_7132 (h.aux_iff_lem_662.2 ⟨1, by rwa [pow_one]⟩) p)).elim fun _ => s.aux_decl_255
  let E : LieSubmodule K ↥(Z ⊓ engel K x) (aux_sym_8707 h K) := ⟨(engel K x).toSubmodule, fun {u _} p => (engel K x).lie_mem u.2.2 p⟩
  have : LieModule.IsNilpotent ↥(Z ⊓ engel K x) E := (isNilpotent_iff_forall' (R := K)).2 fun u =>
    End.isNilpotent_iff_of_finite.2 fun v => ((mem_engel_iff K _ _).1 (en _ u.2.1 u.2.2 v.2)).imp fun M p =>
      Subtype.ext ((LieSubmodule.coe_toEnd_pow K _ _ E u v M).trans p)
  obtain ⟨N, hN⟩ := (LieSubmodule.isNilpotent_iff_exists_self_le_ucs E).1 this
  have w : ∀ j, ∀ v ∈ (⊥ : LieSubmodule K ↥(Z ⊓ engel K x) (aux_sym_8707 h K)).ucs j, (∀ ω ∈ Ω, (ω *ᵥ v : aux_sym_8707 h K) ∈
      (⊥ : LieSubmodule K ↥(Z ⊓ engel K x) (aux_sym_8707 h K)).ucs j) ∧ ∀ z ∈ engel K x, aux_sym_2498 c K z ^ j *ᵥ v = 0 := fun j => by
    induction j with
    | zero => rintro _ rfl; exact ⟨fun ω _ => mulVec_zero ω, fun _ _ => mulVec_zero _⟩
    | succ j ih =>
      simp only [LieSubmodule.ucs_succ, LieSubmodule.mem_normalizer]
      refine fun v p => ⟨fun ω q u => (congrArg (· ∈ _) ?_).mp ((ih _ (p u)).1 ω q), fun z q => ?_⟩
      · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) (cm ω q u.1)).trans (mulVec_mulVec _ _ _).symm)
      refine (mulVec_mulVec _ _ _).symm.trans ((ih (aux_sym_2498 c K z *ᵥ v) ?_).2 z q)
      obtain ⟨M, hM⟩ := h.aux_iff_lem_662.1 q
      refine le_of_submodule_lem_47 (W := Submodule.comap ((mulVecBilin K K).flip v ∘ₗ matrixLinearMapDef_3 c K) ((⊥ : LieSubmodule K ↥(Z ⊓ engel K x) (aux_sym_8707 h K)).ucs j).toSubmodule) (fun ω r u t => ?_)
        (aux_sym_1480 sp (fun ω r => cm ω r x) xU hM)
      have t' := h.aux_iff_lem_662.2 t.2
      exact (congrArg (· ∈ _) ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) (h.aux_eq_lem_1350 (cm ω r) u).symm))).mp
        ((ih _ (p ⟨u, ⟨U'.le_normalizer t.1, aux_sym_10123 u t'⟩, t'⟩)).1 ω r)
  have : (engel K x).IsCartanSubalgebra := ⟨isNilpotent_of_forall_le_engel _ fun z p v q => h.aux_iff_lem_662.2 ⟨N, (w N v (hN q)).2 z p⟩,
    normalizer_engel K x⟩
  have aux_sym_1303 : ∀ b ∈ engel K x, ∀ b' ∈ engel K x, aux_sym_2498 c K b *ᵥ b' = 0 := fun b p b' q =>
    congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x) ⟨b, p⟩ ⟨b', q⟩)
  exact ⟨x, xU, xa, h.alg_hom_of_submodule_lem (𝔱 := (engel K x).toSubmodule) aux_sym_1303 (fun y p => (normalizer_engel K x).le ((mem_normalizer_iff' (engel K x) y).2 p))
    (self_mem_engel K x), fun b b' p q => aux_sym_1303 b (h.aux_iff_lem_662.2 ⟨1, by rwa [pow_one]⟩) b' (h.aux_iff_lem_662.2 ⟨1, by rwa [pow_one]⟩)⟩
omit h in
theorem aux_sym_5355 [Algebra K k] {μ : k} {p q : K[X]} (i : IsIntegral K μ) (e : aeval μ p = aeval μ q) : p %ₘ minpoly K μ = q %ₘ minpoly K μ :=
  modByMonic_eq_of_dvd_sub (minpoly.monic i) (minpoly.dvd K μ (by rw [map_sub, e, sub_self]))
theorem aux_sym_7591.aux_sym_2720 [Algebra K k] [IsAlgClosed k] [IsGalois K k] {ω : Matrix ι ι K} (cm : ∀ x, ω * aux_sym_2498 c K x = aux_sym_2498 c K x * ω)
    (h_step_38434 : aux_sym_5784 (ω.map (algebraMap K k))) {a} (s : aux_sym_5784 ((aux_sym_2498 c K a).map (algebraMap K k))) {f : K[X]} (z : aeval (aux_sym_2498 c K a) f = 0)
    (aux_sym_9828 : ∀ (μ α : k) (v : ι → k), v ≠ 0 → ω.map (algebraMap K k) *ᵥ v = μ • v → aeval α f = 0 → ∃ p : K[X], aeval μ p = α) :
    ∃ y, (∃ s : Finset ℤ, aeval (aux_sym_2498 c K y) (∏ i ∈ s, (X - C i : ℤ[X])) = 0) ∧ ∀ b, aux_sym_2498 c K a *ᵥ b = 0 ↔ aux_sym_2498 c K y *ᵥ b = 0 := by
  classical
  set φ := algebraMap K k
  have aux_sym_8320 : ∀ x, ω.map φ * aux_sym_2498 c k x = aux_sym_2498 c k x * ω.map φ := fun x =>
    aux_lem_7908 (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulLeft k (ω.map φ) ∘ₗ matrixLinearMapDef_3 c k) (LinearMap.mulRight k (ω.map φ) ∘ₗ matrixLinearMapDef_3 c k))
      (fun x _ => show _ * aux_sym_2498 c k _ = aux_sym_2498 c k _ * _ by simpa only [Matrix.map_mul, aux_eq_lem_10227] using congrArg (Matrix.map · φ) (cm x))
      (linear_map_iff_lem_8.2 fun _ => trivial)
  obtain ⟨P, P', d, e, g⟩ := matrix_eq_lem_291 ![ω.map φ, (aux_sym_2498 c K a).map φ] (by simp [Fin.forall_fin_two, aux_eq_lem_10227, aux_sym_8320]) (by simp [s, h_step_38434])
  have aux_sym_6713 : ω.map φ * P = _ := g 0
  have g1 : (aux_sym_2498 c K a).map φ * P = _ := g 1
  generalize d 0 = μ, d 1 = α at aux_sym_6713 g1
  choose p hp using fun i => aux_sym_9828 (μ i) (α i) _ (aux_ne_zero_lem_726 e i) ((aux_lem_28346 _ _ _).1 aux_sym_6713 i)
    (eval_map_algebraMap f (α i) ▸ (aeval_eval_iff_of_poly_lem e g1).1 (by rw [← aeval_eq_of_poly_lem_10, z, Matrix.map_zero _ (map_zero _)]) i)
  have it := Algebra.IsIntegral.isIntegral (R := K) (A := k)
  obtain ⟨l, hl⟩ := lam fun i => p i %ₘ minpoly K (μ i)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun i => l (p i %ₘ minpoly K (μ i))
  choose n hn using hb
  replace hn : ∀ i, (n i : k) = ((b.1 • l (p i %ₘ minpoly K (μ i)) : ℚ) : k) := fun i => by rw [← hn]; simp
  obtain ⟨y, hy⟩ := h.aux_sym_5325 e (d := fun i => (n i : k)) fun i a' b' q => by
    have e1 : μ a' = μ b' := by simpa using aux_sym_6188 e aux_sym_6713 (u := 1) (v := 0) (by simp [aux_sym_8320]) q
    have e2 : μ a' = μ i := by
      simpa using aux_sym_6188 e aux_sym_6713 (u := 0) (v := μ i) (by rw [← h.aux_eq_lem_1350 aux_sym_8320, (aux_lem_28346 _ _ _).1 aux_sym_6713, aux_eq_lem_6648, map_smul]; simp [aux_eq_lem_6648]) q
    have aux_sym_7858 := aux_sym_6188 e g1 (u := 1) (v := α i) (by
      rw [one_smul, ← sub_eq_iff_eq_add', aux_eq_lem_10227, ← h.aux_sym_1028, ← aux_eq_lem_10227, (aux_lem_28346 _ _ _).1 g1, aux_eq_lem_6648, map_smul]; rfl) q
    rw [hn, hn, hn, ← Rat.cast_add, ← smul_add, ← l.map_add, ← e1, ← e2, ← add_modByMonic,
      aux_sym_5355 (it _) (q := p i + p b') (by rw [map_add, hp, aux_sym_7858, one_mul, add_comm, ← hp, ← hp, ← e1, ← e2])]
  have t : ∀ τ : k ≃ₐ[K] k, τ ∘ y = y := fun τ => sub_eq_zero.1 (h.inj _ (by
    let ψ : k →+* k := τ
    have u : ∀ {M : Matrix ι ι k} {d} (_ : M * P = P * diagonal d) i, M.map ψ *ᵥ (P.map ψ)ᵀ i = ψ (d i) • (P.map ψ)ᵀ i := fun r i =>
      (aux_eq_lem_724 ψ _ (Pᵀ i)).symm.trans (by rw [(aux_lem_28346 _ _ _).1 r]; ext; simp)
    have w : ∀ M : Matrix ι ι K, (M.map φ).map ψ = M.map φ := fun M => Matrix.ext fun _ _ => τ.commutes _
    rw [aux_eq_lem_6648, map_sub, sub_eq_zero]
    refine aux_eq_lem_14903 (P := P.map ψ) (P' := P'.map ψ) (by rw [← Matrix.map_mul, e]; simp) fun i =>
      (aux_eq_lem_10227 ψ y ▸ u hy i).trans (aux_sym_9011 e hy fun j q => ?_).symm
    have e1 := co e aux_sym_6713 (w ω ▸ u aux_sym_6713 i) q
    have e2 := co e g1 (w _ ▸ u g1 i) q
    rw [map_intCast, hn, hn, aux_sym_5355 (it _) (q := p i) (by rw [hp, e1, e2, ← hp]; exact (aeval_algHom_apply τ _ _).symm), e1]
    exact congrArg (fun m => ((b.1 • l (p i %ₘ m) : ℚ) : k)) (minpoly.algEquiv_eq τ _)))
  choose x hx using fun i => IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (y i)).2 fun τ => congrFun (t τ) i)
  obtain rfl : φ ∘ x = y := funext hx
  rw [← aux_eq_lem_10227] at hy
  have q : ∀ i, α i = 0 ↔ (n i : k) = 0 := fun i => by
    rw [hn, Rat.cast_eq_zero, smul_eq_zero_iff_right (nonZeroDivisors.coe_ne_zero b)]
    refine ⟨fun r => by rw [aux_sym_5355 (it _) (q := 0) (by rw [hp, r, map_zero]), zero_modByMonic, map_zero], fun r => by_contra fun w =>
      hl i (fun m m0 => smul_ne_zero m0.ne' fun u => w ?_) r⟩
    rw [← hp, ← aeval_modByMonic_eq_self_of_root (minpoly.aeval K (μ i)), u, map_zero]
  refine ⟨x, ⟨Finset.univ.image n, Matrix.map_injective φ.injective ?_⟩, fun v => ⟨fun r => (aux_sym_9054 φ).1 (aux_eq_zero_lem_1367 e g1 hy (fun i => (q i).1)
    ((aux_sym_9054 φ).2 r)), fun r => (aux_sym_9054 φ).1 (aux_eq_zero_lem_1367 e hy g1 (fun i => (q i).2) ((aux_sym_9054 φ).2 r))⟩⟩
  beta_reduce
  rw [← aeval_map_algebraMap K (aux_sym_2498 c K x), aeval_eq_of_poly_lem_10, Matrix.map_zero _ (map_zero φ)]
  refine (aeval_eval_iff_of_poly_lem e hy).2 fun i => ?_
  simp only [Polynomial.map_prod, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_image_of_mem n (Finset.mem_univ i)) (by simp)

end aux_sym_6671.aux_sym_4354
