import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly141

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs64
open aux_sym_6671.aux_sym_4702

theorem sum_eq_of_derivation_finset_lem_9 {F : Type} [Field F] {ι : Type} (s : Finset ι) (r : ι → F)
    (e : ι → Derivation ℤ F F) (x : F) :
    (∑ a ∈ s, r a • e a) x = ∑ a ∈ s, r a * e a x := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, Derivation.smul_apply, ih,
    smul_eq_mul]

theorem sum_eq_of_derivation_ring_hom_lem_2 {F Ω : Type} [Field F] [Field Ω] (φ : F →+* Ω) {n : ℕ}
    (d : Module.Basis (Fin n) F (Derivation ℤ F F)) (D : Derivation ℤ Ω Ω) :
    ∃ c : Fin n → Ω, ∀ f : F, D (φ f) = ∑ a, c a * φ (d a f) := by
  letI : Algebra F Ω := φ.toAlgebra
  let Λ : KaehlerDifferential ℤ F →ₗ[F] (Fin n → F) :=
    LinearMap.pi fun a => (d a).liftKaehlerDifferential
  have hΛ : ∀ f : F, Λ (KaehlerDifferential.D ℤ F f) = fun a => d a f := by
    intro f; funext a
    simp only [Λ, LinearMap.pi_apply, Derivation.liftKaehlerDifferential_comp_D]
  have aux_sym_5181 : LinearMap.ker Λ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro ω hω
    have aux_sym_3246 : ∀ μ : Module.Dual F (KaehlerDifferential ℤ F), μ ω = 0 := by
      intro μ
      have hμ : μ = ∑ a, d.repr (μ.compDer (KaehlerDifferential.D ℤ F)) a •
          (d a).liftKaehlerDifferential := by
        refine LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation ℤ F) (fun x => ?_)
        have h1 : μ (KaehlerDifferential.D ℤ F x) = (μ.compDer (KaehlerDifferential.D ℤ F)) x := rfl
        conv_lhs => rw [h1, ← d.sum_repr (μ.compDer (KaehlerDifferential.D ℤ F))]
        rw [sum_eq_of_derivation_finset_lem_9, LinearMap.sum_apply]
        simp only [LinearMap.smul_apply, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
      rw [hμ, LinearMap.sum_apply]
      refine Finset.sum_eq_zero (fun a _ => ?_)
      rw [LinearMap.smul_apply]
      have e : (d a).liftKaehlerDifferential ω = Λ ω a := rfl
      rw [e, hω]; simp
    first
    | exact (Module.forall_dual_apply_eq_zero_iff F ω).1 aux_sym_3246
    | exact (Module.forall_dual_apply_eq_zero_iff F).1 aux_sym_3246
    | exact Module.eq_zero_of_forall_dual_eq_zero F aux_sym_3246
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective Λ aux_sym_5181
  let δ : Derivation ℤ F Ω := D.compAlgebraMap F
  refine ⟨fun a => δ.liftKaehlerDifferential (G (Pi.single a 1)), fun f => ?_⟩
  have e1 : D (φ f) = δ.liftKaehlerDifferential (KaehlerDifferential.D ℤ F f) := by
    rw [Derivation.liftKaehlerDifferential_comp_D]; rfl
  have e2 : KaehlerDifferential.D ℤ F f = G (Λ (KaehlerDifferential.D ℤ F f)) :=
    (LinearMap.congr_fun hG (KaehlerDifferential.D ℤ F f)).symm
  have aux_sym_7858 : (fun a => d a f) = ∑ a, d a f • (Pi.single a (1 : F) : Fin n → F) := by
    funext b; simp [Finset.sum_apply, Pi.single_apply]
  rw [e1, e2, hΛ, aux_sym_7858, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [map_smul, map_smul, Algebra.smul_def]
  exact mul_comm _ _

def aux_sym_10986 {Ω : Type} [Field Ω] {n : ℕ} (y : Ω) (v : Fin n → Ω) (P : Matrix (Fin n) (Fin n) Ω) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Ω :=
  Matrix.of (Fin.cons (Fin.cons 1 v : Fin (n + 1) → Ω)
    (fun a => (Fin.cons 0 (fun b => y * P a b) : Fin (n + 1) → Ω)) : Fin (n + 1) → Fin (n + 1) → Ω)

def aux_sym_4566 {Ω : Type} [Field Ω] {n : ℕ} (q : Ω) (w : Fin n → Ω) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Ω :=
  Matrix.of (Fin.cons (Fin.cons q (fun _ => 0) : Fin (n + 1) → Ω)
    (fun a => (Fin.cons (w a) (fun b => if a = b then 1 else 0) : Fin (n + 1) → Ω)) :
      Fin (n + 1) → Fin (n + 1) → Ω)

def matrixDef_341 {Ω : Type} [Field Ω] {n : ℕ} (u : Fin (n + 1) → Ω) (c : Fin (n + 1) → Fin n → Ω) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Ω :=
  Matrix.of fun i => (Fin.cons (u i) (c i) : Fin (n + 1) → Ω)

theorem det_eq_of_matrix_lem_22 {Ω : Type} [Field Ω] {n : ℕ} (y : Ω) (v : Fin n → Ω) (P : Matrix (Fin n) (Fin n) Ω) :
    (aux_sym_10986 y v P).det = y ^ n * P.det := by
  have h0 : ∀ i : Fin n, aux_sym_10986 y v P i.succ 0 = 0 := by intro i; simp [aux_sym_10986]
  have hs : (aux_sym_10986 y v P).submatrix (Fin.succAbove 0) Fin.succ = y • P := by
    ext a b; simp [aux_sym_10986, Fin.succAbove_zero]
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hs, Matrix.det_smul,
    Fintype.card_fin]
  simp [aux_sym_10986]

theorem det_eq_lem_78 {Ω : Type} [Field Ω] {n : ℕ} (q : Ω) (w : Fin n → Ω) : (aux_sym_4566 q w).det = q := by
  have h0 : ∀ j : Fin n, aux_sym_4566 q w 0 j.succ = 0 := by intro j; simp [aux_sym_4566]
  have hs : (aux_sym_4566 q w).submatrix Fin.succ (Fin.succAbove 0) = 1 := by
    ext a b; simp [aux_sym_4566, Fin.succAbove_zero, Matrix.one_apply]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hs, Matrix.det_one]
  simp [aux_sym_4566]

theorem eq_of_sum_lem_2 {Ω : Type} [Field Ω] {n : ℕ} (u u' : Fin (n + 1) → Ω) (c : Fin (n + 1) → Fin n → Ω)
    (q : Ω) (w : Fin n → Ω) (hu : ∀ i, u' i = u i * q + ∑ a, c i a * w a) :
    matrixDef_341 u' c = matrixDef_341 u c * aux_sym_4566 q w := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun b => ?_) j
  · simp [matrixDef_341, aux_sym_4566, hu]
  · simp [matrixDef_341, aux_sym_4566]

theorem matrix_eq_of_derivation_ring_hom_lem {F Ω : Type} [Field F] [Field Ω] (φ : F →+* Ω) {n : ℕ}
    (d : Fin n → Derivation ℤ F F) (D : Fin (n + 1) → Derivation ℤ Ω Ω)
    (c : Fin (n + 1) → Fin n → Ω) (hc : ∀ i f, D i (φ f) = ∑ a, c i a * φ (d a f))
    (Z : Fin (n + 1) → Ω) (s : Fin n → F) (aux_sym_5944 : ∀ b, Z b.succ = Z 0 * φ (s b)) :
    (Matrix.of fun i b => D i (Z b)) = matrixDef_341 (fun i => D i (Z 0)) c *
      aux_sym_10986 (Z 0) (fun b => φ (s b)) ((Matrix.of fun a b => d a (s b)).map φ) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun b => ?_) j
  · simp [matrixDef_341, aux_sym_10986]
  · simp only [matrixDef_341, aux_sym_10986, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Matrix.map_apply]
    rw [aux_sym_5944 b, Derivation.leibniz, hc i, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    have e : ∀ x : Fin n, c i x * (Z 0 * φ (d x (s b))) = Z 0 * (c i x * φ (d x (s b))) :=
      fun x => by ring
    simp only [e]
    ring

theorem matrix_det_of_derivation_lem_12 {F Ω : Type} [Field F] [Field Ω] (φ : F →+* Ω) {n : ℕ}
    (d : Module.Basis (Fin n) F (Derivation ℤ F F)) (D : Fin (n + 1) → Derivation ℤ Ω Ω)
    (Y Y' : Fin (n + 1) → Ω) (t t' : Fin n → F) (r : F)
    (ht : ∀ b, φ (t b) = Y b.succ / Y 0) (ht' : ∀ b, φ (t' b) = Y' b.succ / Y' 0)
    (hr : φ r = Y' 0 / Y 0) (h1 : (Matrix.of fun i b => D i (Y b)) = 1) :
    Y' 0 ^ (n + 1) * φ (Matrix.of fun a b => d a (t' b)).det =
      Y 0 ^ (n + 1) * φ (Matrix.of fun a b => d a (t b)).det *
        (Matrix.of fun i b => D i (Y' b)).det := by
  have h_step_33655 : Y 0 ≠ 0 := by
    intro h0
    have e := congrFun (congrFun h1 0) 0
    simp [h0] at e
  choose c hc using fun i => sum_eq_of_derivation_ring_hom_lem_2 φ d (D i)
  have key : ∀ (Z : Fin (n + 1) → Ω) (s : Fin n → F), Z 0 ≠ 0 → (∀ b, φ (s b) = Z b.succ / Z 0) →
      (Matrix.of fun i b => D i (Z b)).det =
        (matrixDef_341 (fun i => D i (Z 0)) c).det * (Z 0 ^ n * φ (Matrix.of fun a b => d a (s b)).det) := by
    intro Z s h_step_1054 hs
    have aux_sym_5944 : ∀ b, Z b.succ = Z 0 * φ (s b) := by
      intro b; rw [hs b, mul_div_left_comm, div_self h_step_1054, mul_one]
    rw [matrix_eq_of_derivation_ring_hom_lem φ d D c hc Z s aux_sym_5944, Matrix.det_mul, det_eq_of_matrix_lem_22, RingHom.map_det]
    rfl
  have aux_sym_5730 := key Y t h_step_33655 ht
  rw [h1, Matrix.det_one] at aux_sym_5730
  by_cases h_step_36306 : Y' 0 = 0
  · have hz : (Matrix.of fun i b => D i (Y' b)).det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero 0 (fun i => by simp [h_step_36306])
    rw [hz, h_step_36306]; simp
  · have h_step_49377 : Y' 0 = Y 0 * φ r := by rw [hr, mul_div_left_comm, div_self h_step_33655, mul_one]
    have h_step_13686 := key Y' t' h_step_36306 ht'
    have hGK : matrixDef_341 (fun i => D i (Y' 0)) c =
        matrixDef_341 (fun i => D i (Y 0)) c * aux_sym_4566 (φ r) (fun a => Y 0 * φ (d a r)) := by
      apply eq_of_sum_lem_2
      intro i
      show D i (Y' 0) = D i (Y 0) * φ r +  ∑ a, c i a * (Y 0 * φ (d a r))
      rw [h_step_49377, Derivation.leibniz, hc i, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
      have e : ∀ x : Fin n, c i x * (Y 0 * φ (d x r)) = Y 0 * (c i x * φ (d x r)) :=
        fun x => by ring
      simp only [e]; ring
    rw [hGK, Matrix.det_mul, det_eq_lem_78] at h_step_13686
    rw [h_step_13686, h_step_49377]
    linear_combination ((Y 0 * φ r) ^ (n + 1) * φ (Matrix.of fun a b => d a (t' b)).det) * aux_sym_5730

theorem aux_eq_lem_7214 (T : aux_sym_6157) {f f' : T.R} (h : ∀ x, T.ev x f = T.ev x f') : f = f' := by
  by_contra aux_sym_8036
  have h0 : f - f' ≠ 0 := sub_ne_zero.mpr aux_sym_8036
  have hl : LinearIndepOn aux_sym_4014 id ({f - f'} : Set T.R) := by
    first
    | exact LinearIndepOn.singleton h0
    | exact (linearIndepOn_singleton_iff aux_sym_4014).mpr h0
  have hc := T.ind _ hl
  have hz : (fun x => T.ev x (f - f')) = 0 := by funext x; simp [map_sub, h x]
  exact LinearIndependent.ne_zero (⟨f - f', Set.mem_singleton _⟩ : ({f - f'} : Set T.R)) hc hz

theorem of_alg_hom_complex_lem_19 (T : aux_sym_6157) {s : ℂˣ} {g : T.G} {Φ : T.R ≃ₐ[aux_sym_4014] T.R} (hP : aux_sym_5800 s g Φ) {j : ℕ} {f : T.R}
    (hf : T.aux_sym_235 j f) : T.aux_sym_235 j (Φ f) := by
  intro u x
  show T.ev (u • x) (Φ f) = u.1 ^ j * T.ev x (Φ f)
  rw [hP (u • x) f, hP x f, T.aux_sym_1126 g u x, smul_smul, mul_comm s u, ← smul_smul]
  exact hf u (s • g • x)

theorem aux_mem_lem_1707 (T : aux_sym_6157) {j : ℕ} {p q : T.R} (hp : T.aux_sym_235 j p) (hq : T.aux_sym_235 j q) :
    T.ι p / T.ι q ∈ T.φ.range := (T.aux_sym_1453 _).2 ⟨j, p, q, hp, hq, rfl⟩

theorem eq_of_ring_hom_lem_378 (T : aux_sym_6157) (Φ : T.R ≃+* T.R) (f : T.R) : T.ext Φ (T.ι f) = T.ι (Φ f) := by
  first
  | exact IsFractionRing.ringEquivOfRingEquiv_algebraMap Φ f
  | simp [aux_sym_6157.ext, IsFractionRing.ringEquivOfRingEquiv_algebraMap]

theorem eq_of_ring_hom_lem_185 (T : aux_sym_6157) (Φ : T.R ≃+* T.R) (p q : T.R) :
    T.ext Φ (T.ι p / T.ι q) = T.ι (Φ p) / T.ι (Φ q) := by
  rw [map_div₀, eq_of_ring_hom_lem_378, eq_of_ring_hom_lem_378]

theorem eq_of_alg_hom_lem_219 (T : aux_sym_6157) (Φ : T.R ≃ₐ[aux_sym_4014] T.R) (f : T.R) :
    T.ext Φ.toRingEquiv (T.ι f) = T.ι (Φ f) := eq_of_ring_hom_lem_378 T _ f

theorem eq_of_alg_hom_lem_146 (T : aux_sym_6157) (Φ : T.R ≃ₐ[aux_sym_4014] T.R) (p q : T.R) :
    T.ext Φ.toRingEquiv (T.ι p / T.ι q) = T.ι (Φ p) / T.ι (Φ q) := eq_of_ring_hom_lem_185 T _ p q

theorem alg_hom_eq_of_ring_hom_complex_lem_8 (T : aux_sym_6157) (Ψ : T.R ≃+* T.R) {s : ℂˣ} {a : aux_sym_4014}
    (hΨ : ∀ x f, T.ev x (Ψ f) = T.ev (s • x) f) (ha : a.1 = s.1) {j : ℕ} {f : T.R}
    (hf : T.aux_sym_235 j f) : Ψ f = algebraMap aux_sym_4014 T.R (a ^ j) * f := by
  apply aux_eq_lem_7214 T
  intro x
  rw [hΨ, map_mul (T.ev x), AlgHom.commutes, show T.ev (s • x) f = s.1 ^ j * T.ev x f from hf s x]
  simp [ha]

theorem eq_of_ring_hom_complex_lem_29 (T : aux_sym_6157) (Ψ : T.R ≃+* T.R) {s : ℂˣ} {a : aux_sym_4014}
    (hΨ : ∀ x f, T.ev x (Ψ f) = T.ev (s • x) f) (ha : a.1 = s.1) :
    ∀ y ∈ T.φ.range, T.ext Ψ y = y := by
  intro y hy
  obtain ⟨j, p, q, hp, hq, rfl⟩ := (T.aux_sym_1453 y).1 hy
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact s.ne_zero (by rw [← ha]; rfl)
  have aux_sym_8036 : T.ι (algebraMap aux_sym_4014 T.R (a ^ j)) ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω),
      map_ne_zero_iff _ (algebraMap aux_sym_4014 T.R).injective]
    exact pow_ne_zero _ ha0
  rw [eq_of_ring_hom_lem_185, alg_hom_eq_of_ring_hom_complex_lem_8 T Ψ hΨ ha hp, alg_hom_eq_of_ring_hom_complex_lem_8 T Ψ hΨ ha hq, map_mul T.ι, map_mul T.ι,
    mul_div_mul_left _ _ aux_sym_8036]

theorem eq_of_alg_hom_complex_lem_7 (T : aux_sym_6157) {s : ℂˣ} {g : T.G} {Φ : T.R ≃ₐ[aux_sym_4014] T.R} {a : aux_sym_4014} (hC : T.complexDef_576)
    (hP : aux_sym_5800 s g Φ) (ha : a.1 = s.1) (t t'' : Fin T.n → T.F)
    (ht : ∀ b, T.φ (t'' b) = T.ext Φ.toRingEquiv (T.φ (t b))) :
    T.ext Φ.toRingEquiv (T.aux_sym_10069 t) = aux_decl_458 T a * T.aux_sym_10069 t'' := by
  let Ψ : T.R ≃+* T.R := (T.ρ g).toRingEquiv.trans Φ.toRingEquiv
  have hΨ : ∀ x f, T.ev x (Ψ f) = T.ev (s • x) f := by
    intro x f
    show T.ev x (Φ (T.ρ g f)) = _
    rw [hP x (T.ρ g f), ← T.aux_sym_1126 g s x, T.aux_sym_2867]
  have hinv : ∀ f, T.ρ g (T.ρ g⁻¹ f) = f := by
    intro f
    first
    | simp
    | (show (T.ρ g * T.ρ g⁻¹) f = f; rw [← map_mul, mul_inv_cancel, map_one]; rfl)
  have hcomp : ∀ ω, T.ext Φ.toRingEquiv ω = T.ext Ψ (T.ext (T.ρ g⁻¹).toRingEquiv ω) := by
    intro ω
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := T.R) ω
    rw [eq_of_ring_hom_lem_185, eq_of_ring_hom_lem_185, eq_of_ring_hom_lem_185]
    show T.ι (Φ p) / T.ι (Φ q) = T.ι (Φ (T.ρ g (T.ρ g⁻¹ p))) / T.ι (Φ (T.ρ g (T.ρ g⁻¹ q)))
    rw [hinv, hinv]
  obtain ⟨-, aux_sym_514, hc3⟩ := hC g⁻¹
  have hfix := eq_of_ring_hom_complex_lem_29 T Ψ hΨ ha
  have h_step_29691 : ∀ b, T.ext (T.ρ g⁻¹).toRingEquiv (T.φ (t b)) ∈ T.φ.range := by
    intro b
    obtain ⟨j, p, q, hp, hq, e⟩ := (T.aux_sym_1453 _).1 (RingHom.mem_range_self T.φ (t b))
    rw [e, eq_of_ring_hom_lem_185]
    exact aux_mem_lem_1707 T (aux_sym_514 j p hp) (aux_sym_514 j q hq)
  have hvol : T.aux_sym_10069 t'' = T.ext (T.ρ g⁻¹).toRingEquiv (T.aux_sym_10069 t) :=
    hc3 t t'' fun b => by rw [ht b, hcomp, hfix _ (h_step_29691 b)]
  rw [hcomp, ← hvol]
  simp only [aux_sym_6157.aux_sym_10069]
  rw [map_mul (T.ext Ψ), eq_of_ring_hom_lem_378, hfix _ (RingHom.mem_range_self T.φ _),
    alg_hom_eq_of_ring_hom_complex_lem_8 T Ψ hΨ ha T.aux_sym_5277.2, pow_one, map_mul T.ι]
  exact mul_assoc _ _ _

theorem aux_lem_2770 : auxDef_6107 := by
  intro T m m' s g Φ s' g' Φ' a a' hC hP hP' ha ha' I I' D hD
  have hz : ∀ b, T.aux_sym_235 1 (Φ (m.z (I b))) := fun b => of_alg_hom_complex_lem_19 T hP (m.aux_sym_7014 _)
  have hz' : ∀ b, T.aux_sym_235 1 (Φ' (m'.z (I' b))) := fun b => of_alg_hom_complex_lem_19 T hP' (m'.aux_sym_7014 _)
  choose t ht using fun b : Fin T.n => RingHom.mem_range.1 (aux_mem_lem_1707 T (m.aux_sym_7014 (I b.succ)) (m.aux_sym_7014 (I 0)))
  choose t' ht' using fun b : Fin T.n =>
    RingHom.mem_range.1 (aux_mem_lem_1707 T (m'.aux_sym_7014 (I' b.succ)) (m'.aux_sym_7014 (I' 0)))
  choose u hu using fun b : Fin T.n => RingHom.mem_range.1 (aux_mem_lem_1707 T (hz b.succ) (hz 0))
  choose u' hu' using fun b : Fin T.n => RingHom.mem_range.1 (aux_mem_lem_1707 T (hz' b.succ) (hz' 0))
  obtain ⟨r, hr⟩ := RingHom.mem_range.1 (aux_mem_lem_1707 T (hz' 0) (hz 0))
  have aux_sym_5952 : T.ι (Φ (m.J I)) = aux_decl_458 T a * (T.ι (Φ (m.z (I 0))) ^ (T.k * (T.n + 1)) * T.aux_sym_10069 u) := by
    have e := congrArg (T.ext Φ.toRingEquiv) (m.jac I t ht)
    rw [eq_of_alg_hom_lem_219, map_mul (T.ext Φ.toRingEquiv), map_pow (T.ext Φ.toRingEquiv), eq_of_alg_hom_lem_219,
      eq_of_alg_hom_complex_lem_7 T hC hP ha t u (fun b => by rw [hu b, ht b, eq_of_alg_hom_lem_146])] at e
    rw [e]; ring
  have hJ' : T.ι (Φ' (m'.J I')) =
      aux_decl_458 T a' * (T.ι (Φ' (m'.z (I' 0))) ^ (T.k * (T.n + 1)) * T.aux_sym_10069 u') := by
    have e := congrArg (T.ext Φ'.toRingEquiv) (m'.jac I' t' ht')
    rw [eq_of_alg_hom_lem_219, map_mul (T.ext Φ'.toRingEquiv), map_pow (T.ext Φ'.toRingEquiv), eq_of_alg_hom_lem_219,
      eq_of_alg_hom_complex_lem_7 T hC hP' ha' t' u' (fun b => by rw [hu' b, ht' b, eq_of_alg_hom_lem_146])] at e
    rw [e]; ring
  have core := matrix_det_of_derivation_lem_12 T.φ T.d D (fun b => T.ι (Φ (m.z (I b)))) (fun b => T.ι (Φ' (m'.z (I' b))))
    u u' r hu hu' hr hD
  beta_reduce at core
  have hk := congrArg (· ^ T.k) core
  simp only [mul_pow] at hk
  rw [aux_sym_5952, hJ']
  simp only [aux_sym_6157.aux_sym_10069, map_mul T.φ, map_pow T.φ]
  rw [pow_mul', pow_mul']
  linear_combination (aux_decl_458 T a * aux_decl_458 T a' * T.ι T.ν * T.φ ↑T.h) * hk

end aux_sym_6671.AuxNs64
