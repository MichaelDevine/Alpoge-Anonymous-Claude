module
public import Proofs.Polynomial.PolyMatrixSubmoduleLe2
public import Proofs.Polynomial.PolyMatrixDetSurjective2
import Proofs.Matrix.MatrixSubmoduleLinearMapEq19

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_10033
namespace AuxNs2650
open AuxStruct26.Sub aux_sym_3844 AuxNs777
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem eq_of_poly_lem_164 (p q : K[X]) (e e' : ℕ) : polyMatrixCoeffDef_3 (p + q) e e' = polyMatrixCoeffDef_3 p e e' + polyMatrixCoeffDef_3 q e e' := by
  ext r i
  simp [polyMatrixCoeffDef_3, add_mul]

theorem eq_of_poly_lem_55 (c : K) (p : K[X]) (e e' : ℕ) : polyMatrixCoeffDef_3 (C c * p) e e' = c • polyMatrixCoeffDef_3 p e e' := by
  ext r i
  simp [polyMatrixCoeffDef_3, mul_assoc]

theorem aux_eq_lem_14380 (p : K × K) {d j : ℕ} (h : j ≤ d) : AuxNs1672.val p d (X ^ j) = p.1 ^ j * p.2 ^ (d - j) := by
  rw [AuxNs1672.sum_lem_207,
    Fin.sum_univ_eq_sum_range (fun i => p.1 ^ i * p.2 ^ (d - i) * (X ^ j : K[X]).coeff i)]
  simp [coeff_X_pow, Nat.lt_succ_of_le h]

theorem eq_of_poly_lem_177 (p : K × K) {q : K[X]} {m e e' : ℕ} (hq : q.natDegree ≤ m) (he : e' = e + m) :
    aux_sym_8762 p e' * polyMatrixCoeffDef_3 q e e' = AuxNs1672.val p m q • aux_sym_8762 p e := by
  subst he
  ext u ⟨i, hi⟩
  have key := AuxNs1672.aux_lem_585 p hq (f' := X ^ i) (d' := e - 1) (by rw [natDegree_X_pow]; omega)
  rw [aux_eq_lem_14380 p (by omega : i ≤ e - 1), AuxNs1672.sum_lem_207 p (m + (e - 1)) (q * X ^ i),
    Fin.sum_univ_eq_sum_range (fun r : ℕ => p.1 ^ r * p.2 ^ (m + (e - 1) - r) * (q * X ^ i : K[X]).coeff r),
    show m + (e - 1) + 1 = e + m by omega] at key
  simp only [Matrix.mul_apply, aux_sym_8762, polyMatrixCoeffDef_3, Matrix.smul_apply, smul_eq_mul]
  rw [show e + m - 1 = m + (e - 1) by omega,
    Fin.sum_univ_eq_sum_range (fun r : ℕ => p.1 ^ r * p.2 ^ (m + (e - 1) - r) * (q * X ^ i : K[X]).coeff r), ← key]

theorem aux_ne_zero_lem_764 {p : K × K} (hp : p ≠ 0) (m : ℕ) : ∃ j ≤ m, AuxNs1672.val p m (X ^ j) ≠ 0 := by
  by_cases h2 : p.2 = 0
  · have h1 : p.1 ≠ 0 := fun h1 => hp (Prod.ext h1 h2)
    exact ⟨m, le_rfl, by simp [aux_eq_lem_14380, h1]⟩
  · exact ⟨0, Nat.zero_le m, by rw [aux_eq_lem_14380 p (Nat.zero_le m)]; simp [h2]⟩

theorem aux_lem_21029 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {n : ℕ} {p : K[X]}
    (hp : p.natDegree ≤ n + 1) :
    ∃ (u : K[X]) (c : K), u.natDegree ≤ n ∧ p = polyMatrixDef_9 g 0 * u + C c * polyMatrixDef_9 g 1 ^ (n + 1) := by
  obtain ⟨y, hy⟩ := AuxNs1672.eq_of_det_lem hg (AuxNs1672.aux_decl_138 (n + 2) p)
  rw [AuxNs1672.sum_eq_of_matrix_lem_30] at hy
  have hpd : p.degree < (n + 2 : ℕ) :=
    (degree_le_of_natDegree_le hp).trans_lt (by norm_cast; omega)
  have hp' := AuxNs1672.eq_of_poly_lem_36 hpd (AuxNs1672.sum_lt_of_matrix_lem g y) hy
  refine ⟨∑ j : Fin (n + 1), C (y j.succ) * (polyMatrixDef_9 g 0 ^ (j : ℕ) * polyMatrixDef_9 g 1 ^ (n - j)), y 0, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have := AuxNs1672.poly_le_of_matrix_lem_3 g 0 j
    have := AuxNs1672.poly_le_of_matrix_lem_3 g 1 (n - j)
    omega
  · rw [hp', Fin.sum_univ_succ, Finset.mul_sum, add_comm (C (y 0) * _)]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.val_succ, show n + 2 - 1 - ((j : ℕ) + 1) = n - j by omega, pow_succ]
      ring
    · simp

theorem eq_of_matrix_det_lem_68 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q m : ℕ) :
    aux_sym_254 (matrixDef_76 g q (m + q)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (polyMatrixCoeffDef_3 (polyMatrixDef_9 g 0 ^ q) m (m + q)) := by
  refine eq_of_matrix_lem_789 ?_ fun x hx => ?_
  · ext i j
    exact congrFun (AuxNs1672.eq_zero_of_poly_det_lem hg q (AuxNs1672.poly_lt_lem_22 j)) i
  · obtain ⟨f, hf, rfl⟩ := AuxNs1672.poly_lt_lem_29 x
    obtain ⟨u, hu, rfl⟩ := AuxNs1672.aux_lem_29245 hg hf hx
    exact ⟨_, AuxNs1672.eq_of_poly_lem_123 _ hu _⟩

section aux_sym_8238
variable {𝒰 : Set (M.Sub Unit)} {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι}

theorem i_inf_lem_4 (h : ∀ j, AuxStruct26.AuxNs457 𝒰 ι (A j)) : AuxStruct26.AuxNs457 𝒰 ι (⨅ j, A j : M.Sub ι) := by
  rw [← Finset.inf_univ_eq_iInf]
  exact AuxStruct26.AuxNs457.of_finset_lem_2 _ fun j _ => h j

theorem i_sup_lem_4 (h : ∀ j, AuxStruct26.AuxNs457 𝒰 ι (A j)) : AuxStruct26.AuxNs457 𝒰 ι (⨆ j, A j : M.Sub ι) := by
  rw [← Finset.sup_univ_eq_iSup]
  exact AuxStruct26.AuxNs457.of_finset_lem _ fun j _ => h j
end aux_sym_8238

section Maps
variable {ι κ J : Type} [Fintype ι] [Fintype κ]

private theorem le_of_matrix_lem (s t : Matrix κ ι K) (B : M.Sub ι) : B.map (s + t) ≤ B.map s ⊔ B.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [aux_eq_lem_4112]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

private theorem aux_le_lem_6595 (c : K) (t : Matrix κ ι K) (B : M.Sub ι) : B.map (c • t) ≤ B.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [aux_eq_lem_12521]
  exact Submodule.smul_mem _ c ⟨x, hx, rfl⟩

private theorem aux_eq_lem_98 {c : K} (hc : c ≠ 0) (t : Matrix κ ι K) (B : M.Sub ι) : B.map (c • t) = B.map t :=
  le_antisymm (aux_le_lem_6595 c t B) (by simpa [smul_smul, inv_mul_cancel₀ hc] using aux_le_lem_6595 c⁻¹ (c • t) B)

private theorem eq_of_matrix_lem_823 {c : K} (hc : c ≠ 0) (t : Matrix κ ι K) :
    aux_sym_254 (c • t) (⊥ : M.Sub κ) = aux_sym_254 t ⊥ := by
  ext x
  simp only [iff_of_matrix_lem, aux_eq_lem_12521, aux_eq_lem_65, Submodule.mem_bot, smul_eq_zero, hc, false_or]

private theorem sum_le_of_matrix_finset_lem (s : Finset J) (t : J → Matrix κ ι K) (B : M.Sub ι) {D : M.Sub κ}
    (h : ∀ j ∈ s, B.map (t j) ≤ D) : B.map (∑ j ∈ s, t j) ≤ D := by
  refine Finset.sum_induction _ (fun t => B.map t ≤ D) (fun _ _ h₁ h₂ => ?_) (by simp) h
  exact (le_of_matrix_lem _ _ _).trans (sup_le h₁ h₂)
end Maps

variable {e e' e'' : ℕ}

def aux_decl_369 (A : M.Sub (Fin e)) (e' : ℕ) : M.Sub (Fin e') :=
  ⨆ i : Fin (e' - e + 1), A.map (polyMatrixCoeffDef_3 (X ^ (i : ℕ)) e e')

variable {A : M.Sub (Fin e)}

theorem aux_le_lem (he : e ≤ e') {B : M.Sub (Fin e')}
    (h : ∀ i, i + e ≤ e' → A.map (polyMatrixCoeffDef_3 (X ^ i) e e') ≤ B) : aux_decl_369 A e' ≤ B :=
  iSup_le fun i => h i (by omega)

theorem aux_le_lem_10551 {p : K[X]} (hp : p.natDegree + e ≤ e') : A.map (polyMatrixCoeffDef_3 p e e') ≤ aux_decl_369 A e' := by
  have hmul : polyMatrixCoeffDef_3 p e e' = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • polyMatrixCoeffDef_3 (X ^ i) e e' := by
    ext r j
    simp only [polyMatrixCoeffDef_3, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    rw [Finset.sum_mul, finsetSum_coeff]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, coeff_C_mul]
  rw [hmul]
  refine sum_le_of_matrix_finset_lem _ _ _ fun i hi => (aux_le_lem_6595 _ _ _).trans ?_
  exact le_iSup_of_le (⟨i, by simp at hi; omega⟩ : Fin (e' - e + 1)) le_rfl

theorem aux_lem_17713 (A : M.Sub (Fin e)) : aux_decl_369 A e = A := by
  refine le_antisymm (aux_le_lem le_rfl fun i hi => ?_) ?_
  · obtain rfl : i = 0 := by omega
    rw [pow_zero, aux_sym_7607, AuxStruct26.Sub.aux_lem_78]
  · simpa [aux_sym_7607] using aux_le_lem_10551 (A := A) (p := 1) (e' := e) (by simp)

theorem aux_eq_lem_15085 (e e' : ℕ) : aux_decl_369 (⊥ : M.Sub (Fin e)) e' = ⊥ :=
  bot_unique (iSup_le fun _ => (AuxStruct26.Sub.eq_of_matrix_lem_14 _).le)

theorem aux_le_lem_24 {A B : M.Sub (Fin e)} (h : A ≤ B) (e' : ℕ) : aux_decl_369 A e' ≤ aux_decl_369 B e' :=
  iSup_mono fun _ => AuxStruct26.Sub.aux_lem_91 _ h

theorem aux_le_lem_10155 {a : AuxStruct302 M} (ha : a.AuxNs387) (he : e ≤ e') : aux_decl_369 (a e) e' ≤ a e' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  exact aux_le_lem he fun i hi => aux_le_lem_3670 ha e d i (by omega)

theorem le_of_poly_lem (he : e ≤ e') {q : K[X]} (hq : q.natDegree + e' ≤ e'') :
    (aux_decl_369 A e').map (polyMatrixCoeffDef_3 q e' e'') ≤ aux_decl_369 A e'' := by
  rw [aux_decl_369, aux_sym_3844.i_sup_eq_of_matrix_lem]
  refine iSup_le fun i => ?_
  have hi : (X ^ (i : ℕ) : K[X]).natDegree + e ≤ e' := by rw [natDegree_X_pow]; omega
  rw [AuxStruct26.Sub.aux_eq_lem_195, eq_of_poly_lem_68 q hi]
  have := natDegree_mul_le (p := q) (q := X ^ (i : ℕ))
  exact aux_le_lem_10551 (by omega)

theorem aux_le_lem_9285 (he : e ≤ e') (aux_sym_7719 : e' ≤ e'') : aux_decl_369 A e'' ≤ aux_decl_369 (aux_decl_369 A e') e'' := by
  refine aux_le_lem (he.trans aux_sym_7719) fun i hi => ?_
  obtain ⟨i₁, i₂, rfl, h₁, h₂⟩ : ∃ i₁ i₂, i = i₂ + i₁ ∧ i₁ + e ≤ e' ∧ i₂ + e' ≤ e'' :=
    ⟨min i (e' - e), i - min i (e' - e), by omega, by omega, by omega⟩
  have h₁' : (X ^ i₁ : K[X]).natDegree + e ≤ e' := by rwa [natDegree_X_pow]
  have h₂' : (X ^ i₂ : K[X]).natDegree + e' ≤ e'' := by rwa [natDegree_X_pow]
  rw [pow_add, ← eq_of_poly_lem_68 _ h₁', ← AuxStruct26.Sub.aux_eq_lem_195]
  exact (AuxStruct26.Sub.aux_lem_91 _ (aux_le_lem_10551 h₁')).trans (aux_le_lem_10551 h₂')

theorem aux_eq_lem_6880 {p : K × K} (hp : p ≠ 0) (he : e ≤ e') : (aux_decl_369 A e').map (aux_sym_8762 p e') = A.map (aux_sym_8762 p e) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  have aux_sym_8921 : ∀ i ≤ d, (X ^ i : K[X]).natDegree ≤ d := fun i hi => by rwa [natDegree_X_pow]
  refine le_antisymm ?_ ?_
  · rw [aux_decl_369, aux_sym_3844.i_sup_eq_of_matrix_lem]
    refine iSup_le fun i => ?_
    rw [AuxStruct26.Sub.aux_eq_lem_195, eq_of_poly_lem_177 p (aux_sym_8921 i (by omega)) rfl]
    exact aux_le_lem_6595 _ _ _
  · obtain ⟨j, hj, aux_sym_8036⟩ := aux_ne_zero_lem_764 hp d
    rw [← aux_eq_lem_98 aux_sym_8036, ← eq_of_poly_lem_177 p (aux_sym_8921 j hj) rfl, ← AuxStruct26.Sub.aux_eq_lem_195]
    exact AuxStruct26.Sub.aux_lem_91 _ (aux_le_lem_10551 (by rw [natDegree_X_pow]; omega))

section Pair
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem aux_le_lem_6417 (j : ℕ) : aux_decl_369 A (e + j + 1) ≤
    (aux_decl_369 A (e + j)).map (auxDef_4167 (g 0 0) (g 0 1) (e + j)) ⊔ A.map (polyMatrixCoeffDef_3 (polyMatrixDef_9 g 1 ^ (j + 1)) e (e + j + 1)) := by
  refine aux_le_lem (by omega) fun i hi => ?_
  obtain ⟨u, c, hu, h_step_33693⟩ := aux_lem_21029 hg (n := j) (p := X ^ i) (by rw [natDegree_X_pow]; omega)
  rw [h_step_33693, eq_of_poly_lem_164, eq_of_poly_lem_55]
  refine (le_of_matrix_lem _ _ _).trans (sup_le_sup ?_ (aux_le_lem_6595 _ _ _))
  have hu' : u.natDegree + e ≤ e + j := by omega
  rw [← eq_of_poly_lem_68 _ hu' (e + j + 1), ← AuxStruct26.Sub.aux_eq_lem_195, aux_sym_1805]
  exact AuxStruct26.Sub.aux_lem_91 _ (aux_le_lem_10551 hu')

theorem aux_le_lem_4093 (n : ℕ) :
    aux_sym_254 (polyMatrixCoeffDef_3 (polyMatrixDef_9 g 1 ^ n) (e + 1) (e + n + 1)) ((⊤ : M.Sub _).map (auxDef_4167 (g 0 0) (g 0 1) (e + n))) ≤
      (⊤ : M.Sub _).map (auxDef_4167 (g 0 0) (g 0 1) e) := by
  have hz : ((-g 0 1, g 0 0) : K × K) ≠ 0 := by
    intro h
    simp_all [Prod.ext_iff, Matrix.det_fin_two]
  have hr : ∀ k, (⊤ : M.Sub (Fin k)).map (auxDef_4167 (g 0 0) (g 0 1) k) = aux_sym_254 (aux_sym_8762 (-g 0 1, g 0 0) (k + 1)) ⊥ := by
    intro k
    rw [aux_eq_lem_10214 hz]
    simp
  have aux_sym_6589 : AuxNs1672.val (-g 0 1, g 0 0) n (polyMatrixDef_9 g 1 ^ n) = g.det ^ n := by
    rw [AuxNs1672.eq_of_matrix_lem_947, Matrix.det_fin_two]; dsimp only; ring
  rw [hr, hr, aux_eq_lem_255, eq_of_poly_lem_177 _ (AuxNs1672.poly_le_of_matrix_lem_3 g 1 n) (by omega), aux_sym_6589,
    eq_of_matrix_lem_823 (pow_ne_zero n hg)]

private theorem aux_eq_lem_13703 {k n : ℕ} (hk : k = e + n) {f : Fin (e + 1) → M.W} {f₁ : Fin k → M.W}
    (h : aux_sym_47 M.W (polyMatrixCoeffDef_3 (polyMatrixDef_9 g 1 ^ n) (e + 1) (k + 1)) f = aux_sym_47 M.W (auxDef_4167 (g 0 0) (g 0 1) k) f₁) :
    ∃ f₂, aux_sym_47 M.W (auxDef_4167 (g 0 0) (g 0 1) e) f₂ = f := by
  subst hk
  obtain ⟨f₂, -, hf₂⟩ := aux_le_lem_4093 hg n ⟨f₁, trivial, h.symm⟩
  exact ⟨f₂, hf₂⟩

theorem aux_le_lem_5685 {a : AuxStruct302 M} (ha : a.AuxNs387) (sat : AuxNs809 a (polyMatrixDef_9 g 1) 1) (e j : ℕ) :
    aux_decl_369 (a e) (e + j + 1) ⊓ (a (e + j)).map (auxDef_4167 (g 0 0) (g 0 1) (e + j)) ≤
      (aux_decl_369 (a e) (e + j)).map (auxDef_4167 (g 0 0) (g 0 1) (e + j)) := by
  refine (inf_le_inf_right _ (aux_le_lem_6417 hg (A := a e) j)).trans ?_
  rw [sup_inf_assoc_of_le _ (AuxStruct26.Sub.aux_lem_91 _ (aux_le_lem_10155 ha (Nat.le_add_right e j)))]
  refine sup_le le_rfl ?_
  rintro _ ⟨⟨f, -, rfl⟩, f₁, hmem, hy⟩
  refine ⟨f₁, ?_, hy⟩
  have hl : ((g 0 0, g 0 1) : K × K) ≠ 0 := by
    intro h
    simp_all [Prod.ext_iff, Matrix.det_fin_two]
  have inj : ∀ {k : ℕ}, Function.Injective (aux_sym_47 M.W (auxDef_4167 (g 0 0) (g 0 1) k)) := by
    intro k x y h
    have hm : x - y ∈ (aux_sym_254 (auxDef_4167 (g 0 0) (g 0 1) k) (⊥ : M.Sub _)).1 := by
      rw [iff_of_matrix_lem, map_sub, h, sub_self]; exact zero_mem _
    rwa [AuxNs1519.aux_eq_lem_16261 hl, aux_eq_lem_65, Submodule.mem_bot, sub_eq_zero] at hm
  cases e with
  | zero =>
    obtain rfl : f₁ = 0 := inj (by rw [hy, Subsingleton.elim f 0, map_zero, map_zero])
    exact zero_mem _
  | succ e₀ =>
    obtain ⟨f₂, rfl⟩ := aux_eq_lem_13703 hg (e := e₀) (k := e₀ + 1 + j) (n := j + 1) (by omega) hy.symm
    have h1 : (C (g 0 0) * X + C (g 0 1)).natDegree + e₀ ≤ e₀ + 1 := by
      have := poly_le_lem_183 (g 0 0) (g 0 1); omega
    have h2 : (polyMatrixDef_9 g 1 ^ (j + 1)).natDegree + e₀ ≤ e₀ + 1 + j := by
      have := AuxNs1672.poly_le_of_matrix_lem_3 g 1 (j + 1); omega
    have h3 : (polyMatrixDef_9 g 1).natDegree + e₀ ≤ e₀ + 1 := by
      have := AuxNs1672.poly_le_of_matrix_lem_2 g 1; omega
    have h4 : (polyMatrixDef_9 g 1 ^ j).natDegree + (e₀ + 1) ≤ e₀ + 1 + j := by
      have := AuxNs1672.poly_le_of_matrix_lem_3 g 1 j; omega
    have h_step_47478 : polyMatrixCoeffDef_3 (polyMatrixDef_9 g 1 ^ (j + 1)) (e₀ + 1) (e₀ + 1 + j + 1) * auxDef_4167 (g 0 0) (g 0 1) e₀ =
        auxDef_4167 (g 0 0) (g 0 1) (e₀ + 1 + j) * polyMatrixCoeffDef_3 (polyMatrixDef_9 g 1 ^ (j + 1)) e₀ (e₀ + 1 + j) := by
      rw [aux_sym_1805, aux_sym_1805, eq_of_poly_lem_68 _ h1, eq_of_poly_lem_68 _ h2, mul_comm (polyMatrixDef_9 g 1 ^ (j + 1))]
    have hf₁ : f₁ = aux_sym_47 M.W (polyMatrixCoeffDef_3 (polyMatrixDef_9 g 1 ^ j) (e₀ + 1) (e₀ + 1 + j))
        (aux_sym_47 M.W (polyMatrixCoeffDef_3 (polyMatrixDef_9 g 1) e₀ (e₀ + 1)) f₂) := by
      rw [aux_sym_2966, eq_of_poly_lem_68 _ h3, ← pow_succ]
      exact inj (by rw [hy, aux_sym_2966, aux_sym_2966, h_step_47478])
    rw [hf₁] at hmem ⊢
    have h_step_25680 : aux_sym_47 M.W (polyMatrixCoeffDef_3 (polyMatrixDef_9 g 1) e₀ (e₀ + 1)) f₂ ∈ (a (e₀ + 1)).1 := by
      rwa [← (sat.pow j).comap_eq (e₀ + 1) (e₀ + 1 + j) rfl]
    exact aux_le_lem_10551 (A := a (e₀ + 1)) h4 ⟨_, h_step_25680, rfl⟩
end Pair

end AuxNs2650
end aux_sym_10033
end aux_sym_4249
