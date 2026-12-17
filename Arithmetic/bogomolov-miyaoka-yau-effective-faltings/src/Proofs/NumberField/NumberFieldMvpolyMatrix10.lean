import Proofs.NumberField.NumberFieldMvpolyFinrank77

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField MvPolynomial

private def aux_sym_7087 {R : Type} [CommRing R] (m : Ideal R) (d : ℕ) (x y : R) : Prop :=
  y ∈ m ^ d ∧ x - y ∈ m ^ (d + 1)

private theorem aux_sym_7087.mul {R : Type} [CommRing R] {m : Ideal R} {d e : ℕ} {x y x' y' : R}
    (h : aux_sym_7087 m d x y) (h' : aux_sym_7087 m e x' y') : aux_sym_7087 m (d + e) (x * x') (y * y') := by
  refine ⟨by rw [pow_add]; exact Ideal.mul_mem_mul h.1 h'.1, ?_⟩
  have hx : x ∈ m ^ d := by
    have := Ideal.add_mem _ h.1 (Ideal.pow_le_pow_right (Nat.le_succ d) h.2)
    rwa [add_sub_cancel] at this
  have e1 : x * x' - y * y' = x * (x' - y') + (x - y) * y' := by ring
  rw [e1]
  refine Ideal.add_mem _ ?_ ?_
  · have := Ideal.mul_mem_mul hx h'.2
    rwa [← pow_add, show d + (e + 1) = d + e + 1 by omega] at this
  · have := Ideal.mul_mem_mul h.2 h'.1
    rwa [← pow_add, show d + 1 + e = d + e + 1 by omega] at this

private theorem aux_sym_7087.aux_sym_62 {R : Type} [CommRing R] (m : Ideal R) : aux_sym_7087 m 0 (1 : R) 1 :=
  ⟨by simp, by simp⟩

private theorem aux_sym_7087.pow {R : Type} [CommRing R] {m : Ideal R} {d : ℕ} {x y : R}
    (h : aux_sym_7087 m d x y) (k : ℕ) : aux_sym_7087 m (d * k) (x ^ k) (y ^ k) := by
  induction k with
  | zero => simpa using aux_sym_7087.aux_sym_62 m
  | succ k ih => rw [Nat.mul_succ, pow_succ, pow_succ]; exact ih.mul h

private theorem aux_sym_7087.aux_decl_100 {R ι : Type} [CommRing R] {m : Ideal R} (u : Finset ι) (d : ι → ℕ)
    (x y : ι → R) (h : ∀ i ∈ u, aux_sym_7087 m (d i) (x i) (y i)) :
    aux_sym_7087 m (∑ i ∈ u, d i) (∏ i ∈ u, x i) (∏ i ∈ u, y i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using aux_sym_7087.aux_sym_62 m
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a u)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem aux_sym_8211 {r : ℕ} (x : Fin r →₀ ℕ) (hx : x.degree < 2) :
    x = 0 ∨ ∃ k, x = Finsupp.single k 1 := by
  by_cases h0 : x = 0
  · exact Or.inl h0
  right
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 h0
  refine ⟨k, ?_⟩
  have hkx : x k ≤ x.degree := Finsupp.le_degree k x
  have aux_sym_6640 : x k = 1 := by simp at hk; omega
  ext j
  by_cases hj : j = k
  · subst hj; simp [aux_sym_6640]
  · rw [Finsupp.single_apply, ite_eq_right_iff.2 (fun h => absurd h.symm hj)]
    by_contra aux_sym_8036
    have : x j + x k ≤ x.degree := by
      rw [Finsupp.degree_eq_sum]
      have := Finset.add_le_sum (f := fun i => x i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j) (Finset.mem_univ k) hj
      exact this
    omega

private theorem coeff_finsupp_of_mvpoly_lem {r : ℕ} {R : Type} [CommRing R] (k : Fin r)
    (p q : MvPolynomial (Fin r) R) :
    (p * q).coeff (Finsupp.single k 1) =
      p.coeff 0 * q.coeff (Finsupp.single k 1) + p.coeff (Finsupp.single k 1) * q.coeff 0 := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ]

private theorem aeval_of_mvpoly_lem_11 {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (k : A →+* B) (v : ι → A)
    (P : MvPolynomial ι ℤ) : k (aeval v P) = aeval (k ∘ v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

section Expansion
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F)

private def mvpolyRingHomAlgHomDef_5 : MvPolynomial (Fin r) ℤ →+* MvPolynomial (Fin r) F :=
  (aeval fun i => C ((s i : 𝓞 F) : F) + X i : MvPolynomial (Fin r) ℤ →ₐ[ℤ] _).toRingHom

private def mvpolyRingHomAlgHomDef_7 : MvPolynomial (Fin r) ℤ →+* F :=
  (aeval fun i => ((s i : 𝓞 F) : F) : MvPolynomial (Fin r) ℤ →ₐ[ℤ] F).toRingHom

private def mvpolyCoeffFinsuppDef_3 (g : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) F :=
  ∑ k, C ((mvpolyRingHomAlgHomDef_5 s g).coeff (Finsupp.single k 1)) * X k

omit [NumberField F] in
private theorem alg_hom_eq_of_mvpoly_lem (P : MvPolynomial (Fin r) ℤ) :
    mvpolyRingHomAlgHomDef_5 s P = map (algebraMap (𝓞 F) F) (aux_sym_6628 s P) := by
  rw [aux_sym_6628, aeval_of_mvpoly_lem_11 (map (algebraMap (𝓞 F) F)) (fun i => C (s i) + X i) P]
  simp [mvpolyRingHomAlgHomDef_5, Function.comp_def]

omit [NumberField F] in
private theorem coeff_eq_of_mvpoly_lem_30 (P : MvPolynomial (Fin r) ℤ) :
    (mvpolyRingHomAlgHomDef_5 s P).coeff 0 = mvpolyRingHomAlgHomDef_7 s P := by
  rw [← constantCoeff_eq]
  simp only [mvpolyRingHomAlgHomDef_5, mvpolyRingHomAlgHomDef_7, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [show (constantCoeff : MvPolynomial (Fin r) F →+* F)
      (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) P)
    = _ from aeval_of_mvpoly_lem_11 _ _ P]
  simp [Function.comp_def]

private theorem iff_of_mvpoly_lem_6 (P : MvPolynomial (Fin r) ℤ) :
    P ∈ aux_decl_31 s ↔ mvpolyRingHomAlgHomDef_7 s P = 0 := by
  rw [aux_decl_31, RingHom.mem_ker]
  simp only [mvpolyRingHomAlgHomDef_7, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [show (aeval fun i => ((s i : 𝓞 F) : F)) P = algebraMap (𝓞 F) F (aeval s P) from
    (aeval_of_mvpoly_lem_11 (algebraMap (𝓞 F) F) s P).symm]
  exact ⟨fun h => by rw [h, map_zero], fun h => IsFractionRing.injective (𝓞 F) F (by simpa using h)⟩

omit [NumberField F] in
private theorem mem_of_mvpoly_lem_49 {a : ℕ} {P : MvPolynomial (Fin r) ℤ}
    (hP : AuxNs6423 a (aux_sym_6628 s P) 0) : mvpolyRingHomAlgHomDef_5 s P ∈ idealOfVars (Fin r) F ^ a := by
  rw [mem_pow_idealOfVars_iff']
  intro x hx
  rw [alg_hom_eq_of_mvpoly_lem, coeff_map, hP x hx]
  simp

private theorem mem_of_mvpoly_lem_57 {k : ℕ} {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ aux_decl_31 s ^ k) :
    mvpolyRingHomAlgHomDef_5 s P ∈ idealOfVars (Fin r) F ^ k := by
  have hle : Ideal.map (mvpolyRingHomAlgHomDef_5 s) (aux_decl_31 s) ≤ idealOfVars (Fin r) F := by
    rw [Ideal.map_le_iff_le_comap]
    intro Q hQ
    rw [Ideal.mem_comap, ← pow_one (idealOfVars (Fin r) F), mem_pow_idealOfVars_iff']
    intro x hx
    have hx0 : x = 0 := by simpa [Finsupp.degree_eq_zero_iff] using Nat.lt_one_iff.1 hx
    rw [hx0, coeff_eq_of_mvpoly_lem_30, ← iff_of_mvpoly_lem_6]
    exact hQ
  have := Ideal.mem_map_of_mem (mvpolyRingHomAlgHomDef_5 s) hP
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono hle k this

private theorem of_mvpoly_lem_148 {g : MvPolynomial (Fin r) ℤ} (hg : g ∈ aux_decl_31 s) :
    aux_sym_7087 (idealOfVars (Fin r) F) 1 (mvpolyRingHomAlgHomDef_5 s g) (mvpolyCoeffFinsuppDef_3 s g) := by
  classical
  constructor
  · rw [pow_one]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · rw [mem_pow_idealOfVars_iff']
    intro x hx
    rcases aux_sym_8211 x hx with rfl | ⟨k, rfl⟩
    · rw [coeff_sub, coeff_eq_of_mvpoly_lem_30, (iff_of_mvpoly_lem_6 s g).1 hg]
      simp [mvpolyCoeffFinsuppDef_3, coeff_C_mul, coeff_X]
    · simp [mvpolyCoeffFinsuppDef_3, coeff_C_mul, coeff_X, Finsupp.single_left_inj]

omit [NumberField F] in
private theorem of_mvpoly_lem_374 (c : MvPolynomial (Fin r) ℤ) :
    aux_sym_7087 (idealOfVars (Fin r) F) 0 (mvpolyRingHomAlgHomDef_5 s c) (C (mvpolyRingHomAlgHomDef_7 s c)) := by
  refine ⟨by simp, ?_⟩
  rw [zero_add, mem_pow_idealOfVars_iff']
  intro x hx
  have hx0 : x = 0 := by simpa [Finsupp.degree_eq_zero_iff] using Nat.lt_one_iff.1 hx
  rw [hx0, coeff_sub, coeff_eq_of_mvpoly_lem_30, coeff_zero_C, sub_self]


private theorem aux_lem_92 {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, AuxNs6423 2 (aux_sym_6628 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ aux_decl_31 s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ aux_decl_31 s)
    (htf : ∀ P ∈ aux_decl_31 s, t * P ∈ Ideal.span (Set.range f)) :
    ∃ σ : MvPolynomial (Fin r) F →ₐ[F] MvPolynomial (Fin r) F,
      (∀ i, σ (X i) ∈ idealOfVars (Fin r) F) ∧ ∀ j, σ (mvpolyCoeffFinsuppDef_3 s (f j)) = X j := by
  classical
  set c : F := mvpolyRingHomAlgHomDef_7 s t * ((δ : 𝓞 F) : F) with h_step_12036
  have hc : c ≠ 0 := mul_ne_zero (fun h => ht ((iff_of_mvpoly_lem_6 s t).2 h)) (by simpa using hδ)
  have aux_sym_10077 : ∀ i, ∃ g : Fin r → MvPolynomial (Fin r) ℤ, ∀ k,
      ∑ j, mvpolyRingHomAlgHomDef_7 s (g j) * (mvpolyRingHomAlgHomDef_5 s (f j)).coeff (Finsupp.single k 1) =
        if i = k then c else 0 := by
    intro i
    obtain ⟨P, hP⟩ := hdiff i
    have hcoeff : ∀ μ : Fin r →₀ ℕ, μ.degree < 2 →
        (mvpolyRingHomAlgHomDef_5 s P).coeff μ = (C ((δ : 𝓞 F) : F) * X i : MvPolynomial (Fin r) F).coeff μ := by
      intro μ hμ
      rw [alg_hom_eq_of_mvpoly_lem, coeff_map, hP μ hμ, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X]
      split_ifs <;> simp
    have h_step_50880 : P ∈ aux_decl_31 s := by
      rw [iff_of_mvpoly_lem_6, ← coeff_eq_of_mvpoly_lem_30, hcoeff 0 (by simp)]
      simp [coeff_C_mul, coeff_X]
    obtain ⟨g, hg⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (htf P h_step_50880)
    refine ⟨g, fun k => ?_⟩
    have h1 := congrArg (fun Q => (mvpolyRingHomAlgHomDef_5 s Q).coeff (Finsupp.single k 1)) hg
    simp only [map_sum, map_mul, coeff_sum, coeff_finsupp_of_mvpoly_lem, coeff_eq_of_mvpoly_lem_30,
      (iff_of_mvpoly_lem_6 s _).1 (hf _), (iff_of_mvpoly_lem_6 s P).1 h_step_50880, mul_zero, add_zero] at h1
    rw [h1, hcoeff _ (by simp), coeff_C_mul, coeff_X]
    by_cases hik : i = k
    · subst hik; simp [h_step_12036, mul_comm]
    · have aux_sym_8036 : Finsupp.single i 1 ≠ Finsupp.single k 1 :=
        fun h => hik (Finsupp.single_left_inj one_ne_zero |>.1 h)
      simp [hik, aux_sym_8036]
  choose g hg using aux_sym_10077
  let B : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun j k => (mvpolyRingHomAlgHomDef_5 s (f j)).coeff (Finsupp.single k 1)
  let H : Matrix (Fin r) (Fin r) F := Matrix.of fun i j => c⁻¹ * mvpolyRingHomAlgHomDef_7 s (g i j)
  have h_step_14151 : H * B = 1 := by
    ext i k
    simp only [Matrix.mul_apply, H, B, Matrix.of_apply, mul_assoc, ← Finset.mul_sum, hg,
      Matrix.one_apply]
    split_ifs <;> simp [hc]
  have h_step_38876 : B * H = 1 := mul_eq_one_comm.1 h_step_14151
  refine ⟨aeval fun i => ∑ k, C (H i k) * X k, fun i => ?_, fun j => ?_⟩
  · rw [aeval_X]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · have h_step_45333 : ∀ k, ∑ i, B j i * H i k = if j = k then 1 else 0 := fun k => by
      have := congrFun (congrFun h_step_38876 j) k
      rwa [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [mvpolyCoeffFinsuppDef_3, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    calc ∑ i, C (B j i) * ∑ k, C (H i k) * X k = ∑ k, C (∑ i, B j i * H i k) * X k := by
          simp only [Finset.mul_sum, map_sum, Finset.sum_mul, map_mul, mul_assoc]
          rw [Finset.sum_comm]
      _ = X j := by simp [h_step_45333]

private theorem aeval_mem_of_mvpoly_ideal_lem_3 {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, AuxNs6423 2 (aux_sym_6628 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ aux_decl_31 s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ aux_decl_31 s)
    (htf : ∀ P ∈ aux_decl_31 s, t * P ∈ Ideal.span (Set.range f)) (n : ℕ)
    (W : MvPolynomial (Fin r) (MvPolynomial (Fin r) ℤ)) (hW : ∀ d, W.coeff d ≠ 0 → d.degree = n)
    (h_step_25290 : mvpolyRingHomAlgHomDef_5 s (aeval f W) ∈ idealOfVars (Fin r) F ^ (n + 1)) :
    aeval f W ∈ aux_decl_31 s ^ (n + 1) := by
  classical
  obtain ⟨σ, h_step_52860, h_step_29290⟩ := aux_lem_92 s hδ hdiff hf ht htf
  set V : MvPolynomial (Fin r) F := map (mvpolyRingHomAlgHomDef_7 s) W with h_step_44768
  have h_step_42453 : mvpolyRingHomAlgHomDef_5 s (aeval f W) - aeval (mvpolyCoeffFinsuppDef_3 s ∘ f) V ∈
      idealOfVars (Fin r) F ^ (n + 1) := by
    have e1 : mvpolyRingHomAlgHomDef_5 s (aeval f W) =
        ∑ d ∈ W.support, mvpolyRingHomAlgHomDef_5 s (W.coeff d) * ∏ i, mvpolyRingHomAlgHomDef_5 s (f i) ^ d i := by
      rw [aeval_def, eval₂_comp_left, eval₂_eq']
      simp
    have e2 : aeval (mvpolyCoeffFinsuppDef_3 s ∘ f) V =
        ∑ d ∈ W.support, C (mvpolyRingHomAlgHomDef_7 s (W.coeff d)) * ∏ i, mvpolyCoeffFinsuppDef_3 s (f i) ^ d i := by
      rw [h_step_44768, aeval_def, eval₂_map, eval₂_eq']
      simp
    rw [e1, e2, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun d hd => ?_
    have aux_sym_8921 := hW d (mem_support_iff.1 hd)
    have h := (of_mvpoly_lem_374 s (W.coeff d)).mul (aux_sym_7087.aux_decl_100 Finset.univ d
      (fun i => mvpolyRingHomAlgHomDef_5 s (f i) ^ d i) (fun i => mvpolyCoeffFinsuppDef_3 s (f i) ^ d i)
      fun i _ => by simpa using (of_mvpoly_lem_148 s (hf i)).pow (d i))
    rw [zero_add, ← Finsupp.degree_eq_sum, aux_sym_8921] at h
    exact h.2
  have hV : aeval (mvpolyCoeffFinsuppDef_3 s ∘ f) V ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have := Ideal.sub_mem _ h_step_25290 h_step_42453
    rwa [sub_sub_cancel] at this
  have h_step_10905 : σ (aeval (mvpolyCoeffFinsuppDef_3 s ∘ f) V) = V := by
    rw [← AlgHom.comp_apply, comp_aeval]
    simp only [Function.comp_apply, h_step_29290]
    exact aeval_X_left_apply V
  have h_step_42434 : Ideal.map σ (idealOfVars (Fin r) F) ≤ idealOfVars (Fin r) F := by
    rw [Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact h_step_52860 i
  have h_step_6005 : V ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have := Ideal.mem_map_of_mem σ hV
    rw [Ideal.map_pow, h_step_10905] at this
    exact Ideal.pow_right_mono h_step_42434 _ this
  have hcoeff : ∀ d, W.coeff d ∈ aux_decl_31 s := by
    intro d
    by_cases h0 : W.coeff d = 0
    · rw [h0]; exact Ideal.zero_mem _
    rw [iff_of_mvpoly_lem_6]
    have := (mem_pow_idealOfVars_iff' _ _).1 h_step_6005 d (by rw [hW d h0]; omega)
    rwa [h_step_44768, coeff_map] at this
  rw [aeval_def, eval₂_eq']
  refine Ideal.sum_mem _ fun d hd => ?_
  rw [pow_succ', Algebra.algebraMap_self, RingHom.id_apply]
  refine Ideal.mul_mem_mul (hcoeff d) ?_
  rw [← hW d (mem_support_iff.1 hd), Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hf i) _

private theorem mem_of_mvpoly_ideal_lem_8 {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, AuxNs6423 2 (aux_sym_6628 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ aux_decl_31 s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ aux_decl_31 s)
    (htf : ∀ P ∈ aux_decl_31 s, t * P ∈ Ideal.span (Set.range f)) (n : ℕ)
    {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ aux_decl_31 s ^ n)
    (h_step_26073 : mvpolyRingHomAlgHomDef_5 s P ∈ idealOfVars (Fin r) F ^ (n + 1)) :
    t ^ n * P ∈ aux_decl_31 s ^ (n + 1) := by
  classical
  let ψ : MvPolynomial (Fin r) (MvPolynomial (Fin r) ℤ) →ₐ[MvPolynomial (Fin r) ℤ]
    MvPolynomial (Fin r) ℤ := aeval f
  have hK : Ideal.map ψ (idealOfVars (Fin r) (MvPolynomial (Fin r) ℤ)) =
      Ideal.span (Set.range f) := by
    rw [idealOfVars, Ideal.map_span, ← Set.range_comp]
    congr 2
    funext i
    simp [ψ]
  have hKI : Ideal.span (Set.range f) ≤ aux_decl_31 s := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hf i
  have aux_sym_1982 : t ^ n * P ∈ Ideal.span (Set.range f) ^ n := by
    have h1 : Ideal.span {t} * aux_decl_31 s ≤ Ideal.span (Set.range f) :=
      Ideal.span_singleton_mul_le_iff.2 htf
    have h2 : t ^ n * P ∈ Ideal.span {t} ^ n * aux_decl_31 s ^ n :=
      Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) n) hP
    rw [← mul_pow] at h2
    exact Ideal.pow_right_mono h1 n h2
  rw [← hK, ← Ideal.map_pow] at aux_sym_1982
  have hsurj : Function.Surjective ψ := fun a => ⟨C a, by simp [ψ]⟩
  obtain ⟨W, hW, h_step_18222⟩ := (Ideal.mem_map_iff_of_surjective ψ hsurj).1 aux_sym_1982
  set W' := homogeneousComponent n W with h_step_16258
  have h_step_12352 : W - W' ∈ idealOfVars (Fin r) (MvPolynomial (Fin r) ℤ) ^ (n + 1) := by
    rw [mem_pow_idealOfVars_iff']
    intro x hx
    rw [coeff_sub, h_step_16258, coeff_homogeneousComponent]
    split_ifs with h
    · exact sub_self _
    · rw [(mem_pow_idealOfVars_iff' _ _).1 hW x (by omega), sub_zero]
  have h_step_55594 : ψ (W - W') ∈ aux_decl_31 s ^ (n + 1) := by
    have := Ideal.mem_map_of_mem ψ h_step_12352
    rw [Ideal.map_pow, hK] at this
    exact Ideal.pow_right_mono hKI _ this
  have h_step_26464 : ∀ d, W'.coeff d ≠ 0 → d.degree = n := by
    intro d hd
    rw [h_step_16258, coeff_homogeneousComponent] at hd
    by_contra h
    exact hd (by simp [h])
  have hsplit : ψ W = ψ W' + ψ (W - W') := by rw [← map_add, add_sub_cancel]
  have h_step_32585 : mvpolyRingHomAlgHomDef_5 s (ψ W') ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have e : ψ W' = t ^ n * P - ψ (W - W') := by rw [← h_step_18222, hsplit, add_sub_cancel_right]
    rw [e, map_sub, map_mul]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h_step_26073) (mem_of_mvpoly_lem_57 s h_step_55594)
  rw [← h_step_18222, hsplit]
  exact Ideal.add_mem _ (aeval_mem_of_mvpoly_ideal_lem_3 s hδ hdiff hf ht htf n W' h_step_26464 h_step_32585) h_step_55594

end Expansion

theorem aux_lem_17067 : auxDef_9205 := by
  intro h_step_22934 F _ _ r a s δ hδ hsurj hdiff P hP
  induction a generalizing P with
  | zero => simp
  | succ n ih =>
    have h_step_43576 : P ∈ aux_decl_31 s ^ n := ih P fun μ hμ => hP μ (by omega)
    have h_step_26073 := mem_of_mvpoly_lem_49 s hP
    by_contra hnot
    have aux_sym_5952 : (aux_decl_31 s ^ (n + 1)).colon {P} ≠ ⊤ := by
      intro h
      have h1 : (1 : MvPolynomial (Fin r) ℤ) ∈ (aux_decl_31 s ^ (n + 1)).colon {P} :=
        h ▸ Submodule.mem_top
      rw [Submodule.mem_colon_singleton, one_smul] at h1
      exact hnot h1
    obtain ⟨M, hM, h_step_6228⟩ := Ideal.exists_le_maximal _ aux_sym_5952
    by_cases hIM : aux_decl_31 s ≤ M
    · obtain ⟨f, hf, t, h_step_14942, htf⟩ := h_step_22934 F r s M hsurj hM hIM
      have hmem := mem_of_mvpoly_ideal_lem_8 s hδ hdiff hf (fun h => h_step_14942 (hIM h)) htf n h_step_43576 h_step_26073
      have : t ^ n ∈ M := h_step_6228 (Submodule.mem_colon_singleton.2 (by rwa [smul_eq_mul]))
      exact h_step_14942 (hM.isPrime.mem_of_pow_mem n this)
    · obtain ⟨u, hu, h_step_25400⟩ := Set.not_subset.1 hIM
      have : u ^ (n + 1) ∈ (aux_decl_31 s ^ (n + 1)).colon {P} :=
        Submodule.mem_colon_singleton.2
          (by rw [smul_eq_mul]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hu _))
      exact h_step_25400 (hM.isPrime.mem_of_pow_mem _ (h_step_6228 this))

end aux_sym_5167.aux_sym_10058
