module
public import Proofs.Measure.MeasureDerivationMatrixEq
public import Proofs.Matrix.MatrixLinearMapAlgHom4
public import Proofs.Derivation.DerivationMatrixDetEqZero2
public import Proofs.Derivation.DerivationMvpolyPoly14
public import Proofs.Measure.MeasureDerivationMvpolyEq
public import Proofs.Derivation.DerivationMatrixDet13

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51 aux_sym_5167.AuxNs256

abbrev auxDef_13519 (g : ℕ) := FractionRing (aux_sym_765 g)

abbrev auxDef_3603 (g : ℕ) : Algebra (auxDef_13519 g) (auxDef_9557 g) := (localizationRingHomDef_4 g).toAlgebra

abbrev auxDef_10163 (g : ℕ) : Module (auxDef_13519 g) (auxDef_9557 g) := (auxDef_3603 g).toModule

abbrev auxDef_3721 (g : ℕ) : SMul (auxDef_13519 g) (auxDef_9557 g) := (auxDef_3603 g).toSMul

attribute [local instance 2000] auxDef_3603 auxDef_10163 auxDef_3721

theorem aux_eq_lem_8970 (z : auxDef_13519 g) (x : auxDef_9557 g) : z • x = localizationRingHomDef_4 g z * x := rfl

theorem AuxNs4417.alg_hom_mem_lem_20 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (auxDef_9557 g)]
    (T : AuxNs4417 g M c B) (b : B) : algebraMap B (auxDef_9557 g) b ∈ subfieldDef g := by
  obtain ⟨z, hz⟩ := T.mem_range b
  exact ⟨z, hz⟩

def auxDef_10763 (M m : ℕ) : Set (auxDef_9557 g) :=
  Set.range fun β : Fin m → aux_sym_10374 g M => ∏ j, algHomDef_256 M (β j)

abbrev aux_decl_745 (M m : ℕ) : Submodule (auxDef_13519 g) (auxDef_9557 g) :=
  Submodule.span (auxDef_13519 g) (auxDef_10763 (g := g) M m)

theorem aux_mem_lem_264 {M n : ℕ} {r z : auxDef_9557 g} (hr : r ∈ subfieldDef g)
    (hz : z ∈ aux_decl_745 (g := g) M n) : r * z ∈ aux_decl_745 (g := g) M n := by
  obtain ⟨w, rfl⟩ := hr
  exact Submodule.smul_mem _ w hz

theorem AuxNs4417.aux_mem_lem_1430 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (auxDef_9557 g)]
    (T : AuxNs4417 g M c B) {m : ℕ} {x : auxDef_9557 g} (hx : x ∈ aux_sym_2433 B (algHomDef_256 (g := g) M) m) :
    x ∈ aux_decl_745 (g := g) M m := by
  have hmul : ∀ (a : aux_sym_10374 g M) (n : ℕ) (z : auxDef_9557 g), z ∈ aux_decl_745 (g := g) M n →
      algHomDef_256 M a * z ∈ aux_decl_745 (g := g) M (n + 1) := by
    intro a n z hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨β, rfl⟩ := hw
      exact Submodule.subset_span ⟨Fin.cons a β, by simp [Fin.prod_univ_succ]⟩
    | zero => simp
    | add u v _ _ hu aux_sym_6589 => rw [mul_add]; exact add_mem hu aux_sym_6589
    | smul r u _ hu => rw [aux_eq_lem_8970, mul_left_comm]; exact aux_mem_lem_264 ⟨r, rfl⟩ hu
  unfold aux_sym_2433 at hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    have h1 := aux_mem_lem_264 (T.alg_hom_mem_lem_20 r)
      (Submodule.subset_span (⟨Fin.elim0, by simp⟩ : (1 : auxDef_9557 g) ∈ auxDef_10763 (g := g) M 0))
    rwa [mul_one] at h1
  | add u v i _ _ hu aux_sym_6589 => exact add_mem hu aux_sym_6589
  | mem_mul w hw i z _ hz =>
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨a, rfl⟩ := hw; exact hmul a i z hz
    | zero => simp
    | add u v _ _ hu aux_sym_6589 => rw [add_mul]; exact add_mem hu aux_sym_6589
    | smul r u _ hu =>
      rw [smul_mul_assoc, Algebra.smul_def]
      exact aux_mem_lem_264 (T.alg_hom_mem_lem_20 r) hu

theorem card_le_of_lin_indep_lem_2 {M m : ℕ} (hM : 0 < M) (hm : 0 < m) {ι : Type} [Fintype ι]
    {v : ι → auxDef_9557 g} (aux_sym_6589 : LinearIndependent (auxDef_13519 g) v)
    (hmem : ∀ i, v i ∈ aux_decl_745 (g := g) M m) : Fintype.card ι ≤ (m * M ^ 2) ^ g := by
  classical
  obtain ⟨b, h_step_23559, h_step_26873, hb⟩ := exists_linearIndependent (auxDef_13519 g) (auxDef_10763 (g := g) M m)
  have key : ∀ t : Finset (auxDef_9557 g), (t : Set (auxDef_9557 g)) ⊆ b → t.card ≤ (m * M ^ 2) ^ g := by
    intro t ht
    by_contra hlt
    choose β hβ using fun z : t => h_step_23559 (ht z.2)
    obtain ⟨q, hq, hrel⟩ := sum_prod_ne_zero_of_card_lem hM hm (by rw [Fintype.card_coe]; omega) β
    have h_step_32504 : ∑ z : t, algebraMap (aux_sym_765 g) (auxDef_13519 g) (q z) • (z : auxDef_9557 g) = 0 := by
      have h := congrArg (algebraMap (auxDef_10433 g) (auxDef_9557 g)) hrel
      simp only [map_sum, map_mul, map_prod, map_zero, alg_hom_eq_lem_91] at h
      rw [← h]
      exact Finset.sum_congr rfl fun z _ => by rw [aux_eq_lem_8970, localization_alg_hom_eq_lem_9, ← hβ z]; rfl
    have h0 := Fintype.linearIndependent_iff.1 (hb.comp (fun z : t => (⟨(z : auxDef_9557 g), ht z.2⟩ : b))
      fun z z' h => Subtype.ext (congrArg Subtype.val h :)) _ h_step_32504
    exact hq (funext fun z => IsFractionRing.injective (aux_sym_765 g) (auxDef_13519 g) ((h0 z).trans (map_zero _).symm))
  have hfin : b.Finite := by
    by_contra hinf
    obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf ((m * M ^ 2) ^ g + 1)
    have := key t ht
    omega
  have := hfin.fintype
  have h := linearIndependent_le_span' v aux_sym_6589 b (by rintro _ ⟨i, rfl⟩; rw [h_step_26873]; exact hmem i)
  rw [Cardinal.mk_fintype, Nat.cast_le] at h
  exact h.trans (by simpa [Set.toFinset_card] using key b.toFinset (by simp))

theorem alg_hom_ne_zero_lem_16 {M m : ℕ} {x : auxDef_9557 g} (hx : x ∈ aux_decl_745 (g := g) M m) :
    ∃ q : aux_sym_765 g, q ≠ 0 ∧ ∃ F : auxDef_10433 g, AuxNs2995 m F ∧
      algebraMap (auxDef_10433 g) (auxDef_9557 g) F = algHomComplexDef_19 g q * x := by
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨β, rfl⟩ := hw
    refine ⟨1, one_ne_zero, ∏ j, auxDef_6720 M (β j), ?_, by rw [map_one, one_mul, map_prod]; rfl⟩
    simpa using card_prod_mem_of_finset_lem_7 Finset.univ _ fun j => aux_lem_18267 M (β j)
  | zero => exact ⟨1, one_ne_zero, 0, aux_lem_10616 m, by simp⟩
  | add u v _ _ hu aux_sym_6589 =>
    obtain ⟨q, hq, F, hF, h_step_33499⟩ := hu
    obtain ⟨q', hq', F', hF', h_step_33782⟩ := aux_sym_6589
    refine ⟨q * q', mul_ne_zero hq hq', algHomComplexDef_21 g q' * F + algHomComplexDef_21 g q * F', ?_, ?_⟩
    · simpa using ((aux_lem_18443 q').mul hF).add ((aux_lem_18443 q).mul hF')
    · rw [map_add, map_mul, map_mul, h_step_33499, h_step_33782, alg_hom_eq_lem_91, alg_hom_eq_lem_91, map_mul]
      ring
  | smul r u _ hu =>
    obtain ⟨q, hq, F, hF, h_step_33499⟩ := hu
    obtain ⟨a, b, hb, hab⟩ := aux_ne_zero_lem_851 (g := g) ⟨r, rfl⟩
    refine ⟨b * q, mul_ne_zero hb hq, algHomComplexDef_21 g a * F, by simpa using (aux_lem_18443 a).mul hF, ?_⟩
    rw [map_mul, h_step_33499, alg_hom_eq_lem_91, aux_eq_lem_8970, ← hab, map_mul]
    ring

section AuxNs4657

variable {M c : ℕ} {B : Type} [CommRing B] [Algebra B (auxDef_9557 g)]
  (P : AuxNs1344 B (aux_sym_10374 g M) g (algHomDef_256 (g := g) M))
  (hd : ∀ j f, P.deriv j f = derivationComplexDef_9 j f) (hcov : P.fld_1612 = auxDef_640 M)
  (hvol : P.volume = auxDef_5615 g c)

include hcov hvol in
theorem aux_mem_lem_2302 (E : Fin g → aux_sym_10374 g M) (i j : Fin g) :
    P.aux_sym_9082 E i j ∈ subfieldDef g := by
  rw [AuxNs1344.aux_sym_9082, hvol, hcov]
  refine mul_mem (mul_mem (natCast_mem _ c) (aux_mem_lem_1157 _)) (det_mem_of_matrix_subfield_lem _ _ fun k l => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  · exact aux_mem_lem_1157 _

include hd in
theorem sum_eq_lem_76 (E : Fin g → aux_sym_10374 g M) (i : Fin g) (x : auxDef_9557 g) :
    P.field E i x = ∑ j, P.aux_sym_9082 E i j * derivationComplexDef_9 j x := by
  simp [AuxNs1344.field, hd]

include hd hcov hvol in
theorem aux_mem_lem_90 (E : Fin g → aux_sym_10374 g M) (i : Fin g) {x : auxDef_9557 g}
    (hx : x ∈ subringDef_3 g) : P.field E i x ∈ subringDef_3 g := by
  rw [sum_eq_lem_76 P hd]
  exact sum_mem fun j _ => mul_mem (aux_eq_lem_11752 (aux_mem_lem_2302 P hcov hvol E i j)).1
    (aux_mem_lem_2630 j hx)

include hd in
theorem aux_eq_lem_7239 (E : Fin g → aux_sym_10374 g M) (i : Fin g) {r : auxDef_9557 g} (hr : r ∈ subfieldDef g)
    (x : auxDef_9557 g) : P.field E i (r * x) = r * P.field E i x := by
  obtain ⟨z, rfl⟩ := hr
  have h0 : P.field E i (localizationRingHomDef_4 g z) = 0 := by simp [sum_eq_lem_76 P hd, eq_zero_of_localization_lem_2]
  rw [Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul]

include hd in
theorem alg_hom_sum_eq_lem_11 (E : Fin g → aux_sym_10374 g M) (j : Fin g) (x : auxDef_9557 g) :
    algebraMap B (auxDef_9557 g) (P.minor E) * derivationComplexDef_9 j x = ∑ i, P.fld_1612 (E i) j * P.field E i x := by
  set A := Matrix.of fun i j => P.fld_1612 (E i) j with hA
  have key : ∀ k, ∑ i, P.fld_1612 (E i) j * P.aux_sym_9082 E i k =
      P.volume * A.det * (1 : Matrix (Fin g) (Fin g) (auxDef_9557 g)) k j := by
    intro k
    have h := congrFun (congrFun (Matrix.adjugate_mul A) k) j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
    rw [mul_assoc, ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [AuxNs1344.aux_sym_9082, Matrix.adjugate_apply, hA, Matrix.of_apply]
    ring
  simp_rw [sum_eq_lem_76 P hd, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, key, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, P.alg_hom_fld_9]
  rfl

def listDef_29 (E : Fin g → aux_sym_10374 g M) (l : List (Fin g)) (x : auxDef_9557 g) : auxDef_9557 g :=
  l.foldr (fun i h => P.field E i h) x

theorem eq_of_list_lem_22 (E : Fin g → aux_sym_10374 g M) (l : List (Fin g)) (i : Fin g)
    (x : auxDef_9557 g) : listDef_29 P E (l ++ [i]) x = listDef_29 P E l (P.field E i x) := by
  simp [listDef_29, List.foldr_append]

theorem sum_eq_of_finset_list_lem_3 (E : Fin g → aux_sym_10374 g M) (l : List (Fin g)) {ι : Type} (s : Finset ι)
    (f : ι → auxDef_9557 g) : listDef_29 P E l (∑ k ∈ s, f k) = ∑ k ∈ s, listDef_29 P E l (f k) := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (congrArg (P.field E i) ih).trans (map_sum _ _ _)

include hd in
theorem eq_of_list_lem_4 (E : Fin g → aux_sym_10374 g M) (l : List (Fin g)) {r : auxDef_9557 g}
    (hr : r ∈ subfieldDef g) (x : auxDef_9557 g) : listDef_29 P E l (r * x) = r * listDef_29 P E l x := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (congrArg (P.field E i) ih).trans (aux_eq_lem_7239 P hd E i hr _)

include hd hcov hvol in
theorem mem_of_list_lem_38 (E : Fin g → aux_sym_10374 g M) (l : List (Fin g)) {x : auxDef_9557 g}
    (hx : x ∈ subringDef_3 g) : listDef_29 P E l x ∈ subringDef_3 g := by
  induction l with
  | nil => exact hx
  | cons i l ih => exact aux_mem_lem_90 P hd hcov hvol E i ih

include hd hcov hvol in
theorem eq_zero_of_alg_hom_list_lem {E : Fin g → aux_sym_10374 g M} (hμ : algebraMap B (auxDef_9557 g) (P.minor E) ≠ 0)
    (h_step_39378 : algebraMap B (auxDef_9557 g) (P.minor E) ∈ subfieldDef g) {h : auxDef_9557 g} (hh : h ∈ subringDef_3 g)
    (hV : ∀ l, auxDef_6290 (listDef_29 P E l h) = 0) (l : List (Fin g)) :
    listDef_26 l h ∈ subringDef_3 g ∧ ∀ l', auxDef_6290 (listDef_29 P E l' (listDef_26 l h)) = 0 := by
  induction l with
  | nil => exact ⟨hh, hV⟩
  | cons j l ih =>
    obtain ⟨hz, hW⟩ := ih
    refine ⟨aux_mem_lem_2630 j hz, fun l' => ?_⟩
    set μ := algebraMap B (auxDef_9557 g) (P.minor E)
    have h_step_36023 : ∀ i, μ⁻¹ * P.fld_1612 (E i) j ∈ subfieldDef g := fun i =>
      mul_mem (inv_mem h_step_39378) (by rw [hcov]; exact aux_mem_lem_1157 _)
    have hmem : ∀ i, listDef_29 P E l' (P.field E i (listDef_26 l h)) ∈ subringDef_3 g := fun i =>
      mem_of_list_lem_38 P hd hcov hvol E l' (aux_mem_lem_90 P hd hcov hvol E i hz)
    have aux_sym_4200 : derivationComplexDef_9 j (listDef_26 l h) = ∑ i, (μ⁻¹ * P.fld_1612 (E i) j) * P.field E i (listDef_26 l h) := by
      rw [← inv_mul_cancel_left₀ hμ (derivationComplexDef_9 j _), alg_hom_sum_eq_lem_11 P hd, Finset.mul_sum]
      simp_rw [mul_assoc]
    show auxDef_6290 (listDef_29 P E l' (derivationComplexDef_9 j (listDef_26 l h))) = 0
    rw [aux_sym_4200, sum_eq_of_finset_list_lem_3, Finset.sum_congr rfl fun i _ => eq_of_list_lem_4 P hd E l' (h_step_36023 i) _,
      sum_eq_of_finset_lem_116 _ _ fun i _ => mul_mem (aux_eq_lem_11752 (h_step_36023 i)).1 (hmem i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [aux_eq_lem_6406 (aux_eq_lem_11752 (h_step_36023 i)).1 (hmem i), ← eq_of_list_lem_22, hW,
      mul_zero]

theorem mem_of_list_lem_43 (E : Fin g → aux_sym_10374 g M) (c₀ : aux_sym_10374 g M) {m : ℕ}
    {s : auxDef_9557 g} (hs : s ∈ aux_sym_2433 B (algHomDef_256 (g := g) M) m) (l : List (Fin g)) :
    algHomDef_256 M c₀ ^ (m + 2 * l.length) * listDef_29 P E l (s / algHomDef_256 M c₀ ^ m) ∈
      aux_sym_2433 B (algHomDef_256 (g := g) M) (m + 2 * l.length) := by
  have hy := aux_ne_zero_lem_680 (g := g) M
  induction l with
  | nil =>
    show algHomDef_256 M c₀ ^ (m + 2 * 0) * (s / algHomDef_256 M c₀ ^ m) ∈ _
    rwa [mul_zero, add_zero, mul_div_cancel₀ s (pow_ne_zero _ (hy c₀))]
  | cons i l ih =>
    have h1 := P.aux_mem_lem_2168 hy E i c₀ ih
    rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (hy c₀))] at h1
    rwa [List.length_cons, show m + 2 * (l.length + 1) = m + 2 * l.length + 2 by ring]

include hd hcov hvol in
theorem eq_zero_of_alg_hom_lem_48 {E : Fin g → aux_sym_10374 g M}
    (hμ : algebraMap B (auxDef_9557 g) (P.minor E) ≠ 0) (h_step_39378 : algebraMap B (auxDef_9557 g) (P.minor E) ∈ subfieldDef g)
    {c₀ : aux_sym_10374 g M} (hc₀ : aux_sym_3115 M c₀ ≠ 0) {m : ℕ} {s : auxDef_9557 g} (hs : s ∈ aux_decl_745 (g := g) M m)
    (h : ∀ l, auxDef_6290 (algHomDef_256 M c₀ ^ (m + 2 * l.length) *
      listDef_29 P E l (s / algHomDef_256 M c₀ ^ m)) = 0) : s = 0 := by
  obtain ⟨q, hq, F, hF, hFs⟩ := alg_hom_ne_zero_lem_16 hs
  set y₀ := algHomDef_256 (g := g) M c₀ with hy₀
  have h_step_54543 : y₀ ∈ subringDef_3 g := alg_hom_mem_lem_52 _
  have h_step_53633 : y₀⁻¹ ∈ subringDef_3 g := ⟨1, auxDef_6720 M c₀, by rwa [aux_eq_lem_10074],
    by rw [map_one]; exact inv_mul_cancel₀ (aux_ne_zero_lem_680 M c₀)⟩
  have hfz : s / y₀ ^ m ∈ subringDef_3 g := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_mem ⟨F, algHomComplexDef_21 g q, by rwa [aux_eq_lem_7222], by rw [alg_hom_eq_lem_91, hFs, mul_comm]⟩
      (pow_mem h_step_53633 m)
  have hV : ∀ l, auxDef_6290 (listDef_29 P E l (s / y₀ ^ m)) = 0 := fun l => by
    have h1 := h l
    rw [aux_eq_lem_6406 (pow_mem h_step_54543 _) (mem_of_list_lem_38 P hd hcov hvol E l hfz), hy₀, algHomDef_256,
      ← map_pow, alg_hom_eq_lem_240, map_pow, aux_eq_lem_10074] at h1
    exact (mul_eq_zero.1 h1).resolve_left (aux_ne_zero_lem_1142 (pow_ne_zero _ hc₀))
  have e : algebraMap (auxDef_10433 g) (auxDef_9557 g) F = (algHomComplexDef_19 g q * y₀ ^ m) * (s / y₀ ^ m) := by
    rw [hFs, mul_assoc, mul_div_cancel₀ s (pow_ne_zero _ (aux_ne_zero_lem_680 M c₀))]
  have hqz : algHomComplexDef_19 g q ∈ subringDef_3 g := alg_hom_mem_lem_52 (algHomComplexDef_21 g q)
  have hF0 : F = 0 := eq_zero_of_list_lem_6 hF fun l => by
    have h2 := eq_zero_of_list_lem_2 (mul_mem hqz (pow_mem h_step_54543 m)) hfz
      (fun l => (eq_zero_of_alg_hom_list_lem P hd hcov hvol hμ h_step_39378 hfz hV l).2 []) l
    rw [← e, alg_hom_of_list_lem, alg_hom_eq_lem_240] at h2
    exact aux_injective_lem_72 (h2.trans (map_zero _).symm)
  rw [hF0, map_zero] at hFs
  exact (mul_eq_zero.1 hFs.symm).resolve_left (aux_ne_zero_lem_1142 hq)

end AuxNs4657

section Bound

variable {M c : ℕ} {B : Type} [CommRing B] [Algebra B (auxDef_9557 g)]

def AuxNs4417.algHomSubalgebraDef_7 (T : AuxNs4417 g M c B) : Subalgebra B (auxDef_9557 g) where
  carrier := {x | x ∈ subringDef_3 g ∧ auxDef_6290 x ∈ Set.range (algebraMap B (auxDef_9557 g))}
  mul_mem' := by
    rintro x x' ⟨hx, b, hb⟩ ⟨hx', b', hb'⟩
    exact ⟨mul_mem hx hx', b * b', by rw [aux_eq_lem_6406 hx hx', map_mul, hb, hb']⟩
  add_mem' := by
    rintro x x' ⟨hx, b, hb⟩ ⟨hx', b', hb'⟩
    exact ⟨add_mem hx hx', b + b', by rw [aux_eq_lem_3040 hx hx', map_add, hb, hb']⟩
  algebraMap_mem' b := by
    obtain ⟨h1, h2⟩ := aux_eq_lem_11752 (T.alg_hom_mem_lem_20 b)
    exact ⟨h1, b, h2.symm⟩

theorem AuxNs4417.subalgebra_le_lem_2 (T : AuxNs4417 g M c B) (n : ℕ) :
    aux_sym_2433 B (algHomDef_256 (g := g) M) n ≤ Subalgebra.toSubmodule T.algHomSubalgebraDef_7 := by
  have hy : ∀ a, algHomDef_256 (g := g) M a ∈ T.algHomSubalgebraDef_7 := fun a =>
    ⟨alg_hom_mem_lem_52 _, T.null a, by
      rw [algHomDef_256, alg_hom_eq_lem_240, aux_eq_lem_10074, T.alg_hom_fld_14]⟩
  induction n with
  | zero => rw [aux_sym_2433, pow_zero, Submodule.one_le]; exact T.algHomSubalgebraDef_7.one_mem
  | succ n ih =>
    rw [aux_sym_2433, pow_succ', Submodule.mul_le]
    exact fun u hu v aux_sym_6589 => T.algHomSubalgebraDef_7.mul_mem
      ((Submodule.span_le (p := Subalgebra.toSubmodule T.algHomSubalgebraDef_7)).2 (Set.range_subset_iff.2 hy) hu) (ih aux_sym_6589)

theorem AuxNs4417.lin_indep_lem_71 (hM : 0 < M) (h2 : 2 ∣ M) (T : AuxNs4417 g M c B) {m : ℕ}
    {ι : Type} [Fintype ι] {v : ι → auxDef_9557 g} (aux_sym_6589 : LinearIndependent B v)
    (hmem : ∀ i, v i ∈ aux_sym_2433 B (algHomDef_256 (g := g) M) m) : LinearIndependent (auxDef_13519 g) v := by
  classical
  have : IsDomain B := T.injective.isDomain
  obtain ⟨P, hd, hcov, hvol, aux_sym_2099⟩ := T.measure_deriv_eq_lem hM h2
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, T.null c₀ ≠ 0 := by
    by_contra hn
    push Not at hn
    have h1 := T.ideal_fld_2 (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
    exact bot_ne_top ((Ideal.span_eq_bot.2 (by rintro _ ⟨a, -, rfl⟩; exact hn a)).symm.trans h1)
  obtain ⟨E, hE⟩ : ∃ E, T.minor E ≠ 0 := by
    by_contra hn
    push Not at hn
    exact bot_ne_top ((Ideal.span_eq_bot.2 (by rintro _ ⟨E, rfl⟩; exact hn E)).symm.trans T.aux_sym_2128)
  have hθ : aux_sym_3115 M c₀ ≠ 0 := fun h0 => hc₀ (T.injective (by rw [T.alg_hom_fld_14, h0, map_zero, map_zero]))
  have hμ : algebraMap B (auxDef_9557 g) (P.minor E) ≠ 0 := by
    rw [aux_sym_2099]
    exact fun h0 => hE (T.injective (h0.trans (map_zero _).symm))
  set y₀ := algHomDef_256 (g := g) M c₀
  have aux_sym_1515 : ∀ l i, y₀ ^ (m + 2 * l.length) * listDef_29 P E l (v i / y₀ ^ m) ∈ T.algHomSubalgebraDef_7 :=
    fun l i => T.subalgebra_le_lem_2 _ (mem_of_list_lem_43 P E c₀ (hmem i) l)
  have aux_sym_8385 : ∀ z : ι → auxDef_9557 g, (∀ i, z i ∈ subfieldDef g) → ∀ l,
      auxDef_6290 (y₀ ^ (m + 2 * l.length) * listDef_29 P E l ((∑ i, z i * v i) / y₀ ^ m)) =
        ∑ i, z i * auxDef_6290 (y₀ ^ (m + 2 * l.length) * listDef_29 P E l (v i / y₀ ^ m)) := by
    intro z hz l
    have hz' := fun i => aux_eq_lem_11752 (hz i)
    rw [Finset.sum_div, sum_eq_of_finset_list_lem_3, Finset.mul_sum, Finset.sum_congr rfl fun i _ => by
      rw [mul_div_assoc, eq_of_list_lem_4 P hd E l (hz i), mul_left_comm],
      sum_eq_of_finset_lem_116 _ _ fun i _ => mul_mem (hz' i).1 (aux_sym_1515 l i).1]
    exact Finset.sum_congr rfl fun i _ => by rw [aux_eq_lem_6406 (hz' i).1 (aux_sym_1515 l i).1, (hz' i).2]
  choose w hw using fun (l : List (Fin g)) (i : ι) => (aux_sym_1515 l i).2
  rw [Fintype.linearIndependent_iff]
  intro a ha i₀
  by_contra hi₀
  obtain ⟨b, ⟨i₁, -, hb⟩, h_step_9575⟩ := sum_ne_zero_of_alg_hom_finset_lem T.injective Finset.univ (fun i l => w l i)
    (fun i => localizationRingHomDef_4 g (a i)) ⟨i₀, Finset.mem_univ _, (map_ne_zero _).2 hi₀⟩ fun l => by
      simp_rw [hw]
      rw [← aux_sym_8385 _ (fun i => ⟨a i, rfl⟩) l, show ∑ i, localizationRingHomDef_4 g (a i) * v i = 0 from ha, zero_div,
        show listDef_29 P E l 0 = 0 by simpa using sum_eq_of_finset_list_lem_3 P E l (∅ : Finset (Fin 1)) fun _ => 0, mul_zero]
      simpa using alg_hom_eq_lem_240 (g := g) 0
  refine hb (Fintype.linearIndependent_iff.1 aux_sym_6589 b ?_ i₁)
  simp only [Algebra.smul_def]
  refine eq_zero_of_alg_hom_lem_48 P hd hcov hvol hμ (T.alg_hom_mem_lem_20 _) hθ
    (sum_mem fun i _ => aux_mem_lem_264 (T.alg_hom_mem_lem_20 _) (T.aux_mem_lem_1430 (hmem i)))
    fun l => ?_
  rw [aux_sym_8385 _ (fun i => T.alg_hom_mem_lem_20 _) l]
  simp_rw [← hw, ← map_mul, ← map_sum]
  rw [h_step_9575 l, map_zero]

end Bound

theorem AuxNs4417.aux_le_lem_1466 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (auxDef_9557 g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : AuxNs4417 g M c B) {m : ℕ} (hm : 0 < m) :
    Module.rank B (aux_sym_2433 B (algHomDef_256 (g := g) M) m) ≤ ((m * M ^ 2) ^ g : ℕ) := by
  have : Nontrivial B := ⟨⟨0, 1, fun h => zero_ne_one
    ((map_zero (algebraMap B (auxDef_9557 g))).symm.trans ((congrArg _ h).trans (map_one _)))⟩⟩
  refine rank_le fun s hs => ?_
  have h := card_le_of_lin_indep_lem_2 hM hm (T.lin_indep_lem_71 hM h2
    (hs.map' (aux_sym_2433 B (algHomDef_256 (g := g) M) m).subtype (Submodule.ker_subtype _)) fun i => i.1.2)
    fun i => T.aux_mem_lem_1430 i.1.2
  rwa [Fintype.card_coe] at h

end aux_sym_5167.aux_sym_6953
