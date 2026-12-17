import Proofs.Matrix.MatrixLinearMapSubgroupIff
import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.NumberField.NumberFieldMvpolyMatrix38

namespace AuxNs4304.AuxNs98

open AuxNs2092.K aux_sym_1701 Matrix SchemeGaloisNs CategoryTheory AlgebraicGeometry AuxNs3983

namespace AuxNs1616

variable {K : AuxStruct297} {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {m g k : ℕ} {c : AuxNs6103 A.X (Fin m)}
  {u : (Fin g → ℂ) →+ aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014))} (Z : AuxNs6204 c u k)

def aux_sym_271 (c : AuxNs6103 A.X (Fin m)) : aux_sym_1701.AuxStruct9 A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

theorem aux_ne_zero_lem_932 (a : V (Fin g)) : ∃ i, Z.form i a ≠ 0 := by
  obtain ⟨j, -, hj, -⟩ := Z.aux_sym_9165 a
  exact ⟨j, hj.ne_zero⟩

theorem complex_ne_zero_lem_35 {σ : RingAut ℂ} {x x' : V (Fin g)} (h : Z.AuxNs3684 σ x x') :
    ∃ w : ℂ, w ≠ 0 ∧ ∀ i, σ (Z.form i x) = w * Z.form i x' := by
  have hx : (aux_sym_271 c).aux_sym_6738 (schemeRingHomDef_27 (σ : ℂ →+* ℂ) ≫ (Z.cover x).aux_decl_92) fun i => σ (Z.form i x) :=
    aux_sym_1701.AuxStruct9.aux_sym_6738.map (aux_sym_271 c) (σ : ℂ →+* ℂ) (Z.aux_sym_9165 x)
  rw [← h] at hx
  obtain ⟨w, hw⟩ := (aux_sym_1701.AuxStruct9.aux_sym_6738.smul (aux_sym_271 c) (Z.aux_sym_9165 x')).1 hx
  exact ⟨w, w.ne_zero, fun i => congrFun hw i⟩

theorem of_complex_lem_650 {σ : SchemeGaloisNs.aux_sym_34 (e '' K)} {x x' : V (Fin g)} {w : ℂ} (w₀ : w ≠ 0)
    (h : ∀ i, σ.1 (Z.form i x) = w * Z.form i x') : Z.AuxNs3684 σ.1 x x' := by
  have fix : (σ.1 : ℂ →+* ℂ).comp (e.comp (algebraMap K aux_sym_4014)) = e.comp (algebraMap K aux_sym_4014) :=
    RingHom.ext fun z => σ.2 _ ⟨_, z.2, rfl⟩
  set Q := aux_sym_3628.map A (σ.1 : ℂ →+* ℂ) fix (Z.cover x)
  have hQ : Q.aux_decl_92 = schemeRingHomDef_27 (σ.1 : ℂ →+* ℂ) ≫ (Z.cover x).aux_decl_92 := rfl
  have h₁ : (aux_sym_271 c).aux_sym_6738 Q.aux_decl_92 fun i => σ.1 (Z.form i x) :=
    hQ ▸ aux_sym_1701.AuxStruct9.aux_sym_6738.map (aux_sym_271 c) (σ.1 : ℂ →+* ℂ) (Z.aux_sym_9165 x)
  have h₂ : (aux_sym_271 c).aux_sym_6738 Q.aux_decl_92 (Z.form · x') :=
    (aux_sym_1701.AuxStruct9.aux_sym_6738.smul (aux_sym_271 c) h₁).2 ⟨(Units.mk0 w w₀)⁻¹, funext fun i => by
      simp [h i, Units.smul_def, w₀]⟩
  have e₁ : Q.hom = (Z.cover x').hom := aux_sym_1701.AuxStruct9.aux_sym_6738.ext (aux_sym_271 c) h₂ (Z.aux_sym_9165 x')
  show (Z.cover x').aux_decl_92 = _
  rw [← hQ]
  exact (congrArg (fun P => P.left) e₁).symm

theorem aux_eq_lem_4206 (s : ℝ) : ex ((((2 ^ 2 : ℕ) : ℝ) : ℂ) * (s : ℂ)) = ex (s : ℂ) ^ 4 := by
  simp only [ex, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem aux_sym_8660 {Ω : Matrix (Fin g) (Fin g) ℂ} {d d' : ℝ} {F G : V (Fin g) → ℂ} (hF : aux_sym_8435 Ω d F) (hG : aux_sym_8435 Ω d' G) :
    aux_sym_8435 Ω (d + d') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e']
  simp only [ex, Complex.ofReal_add, add_mul, mul_add, Complex.exp_add]
  ring

theorem of_matrix_complex_lem_9 {Ω : Matrix (Fin g) (Fin g) ℂ} {d : ℝ} {F : V (Fin g) → ℂ} (hF : aux_sym_8435 Ω d F) :
    aux_sym_8435 Ω d fun a => F (-a) := by
  obtain ⟨f, hf, e⟩ := hF
  have hc (x : Fin g → ℝ) : aux_sym_822 (-x) = -aux_sym_822 x := funext fun i => by simp [aux_sym_822]
  have hp (a : V (Fin g)) : aux_sym_5201 Ω (-a) = -aux_sym_5201 Ω a := by simp [aux_sym_5201, hc, mulVec_neg]; abel
  refine ⟨fun z => f (-z), hf.comp differentiable_id.neg, fun a => ?_⟩
  show F (-a) = _
  rw [e, hp, Prod.fst_neg, hc, neg_dotProduct, dotProduct_neg, neg_neg]

theorem aux_lem_31692 (i : Fin 4 → Fin m) : aux_sym_8435 Z.Ω ((2 ^ 2 : ℕ) : ℝ) (Z.aux_decl_263 i) := by
  have h := aux_sym_8660 (aux_sym_8660 (Z.aux_sym_4241 (i 0)) (of_matrix_complex_lem_9 (Z.aux_sym_4241 (i 1))))
    (aux_sym_8660 (Z.aux_sym_4241 (i 2)) (of_matrix_complex_lem_9 (Z.aux_sym_4241 (i 3))))
  convert h using 1 <;> first | rfl | norm_num

theorem aux_eq_lem_10767 {b : V (Fin g)} (hb : Z.cover b = 0) (i : Fin 4 → Fin m) :
    aux_sym_79 ((2 ^ 2 : ℕ) : ℝ) b (Z.aux_decl_263 i) = Z.aux_decl_263 i := by
  obtain ⟨χ, hχ⟩ := Z.periodic b hb
  obtain ⟨χ', hχ'⟩ := Z.periodic (-b) (by rw [map_neg, hb, neg_zero])
  have plus (j x) : ex ((sym b x : ℝ) : ℂ) * Z.form j (x + b) = χ * Z.form j x := by
    simpa [aux_sym_79] using congrFun (hχ j) x
  have minus (j x) : ex ((sym b x : ℝ) : ℂ) * Z.form j (-(x + b)) = χ' * Z.form j (-x) := by
    have := congrFun (hχ' j) (-x)
    simp only [aux_sym_79, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul] at this
    rw [show sym (-b) (-x) = sym b x by simp [sym], show -x + -b = -(x + b) by abel] at this
    exact this
  have one : χ * χ' = 1 := by
    obtain ⟨j, hj⟩ := aux_ne_zero_lem_932 Z 0
    have h₁ := plus j (-b)
    have h₂ := congrFun (hχ' j) 0
    simp only [aux_sym_79, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul, zero_add, neg_add_cancel] at h₁ h₂
    have s₀ : sym b (-b) = 0 := by simp [sym, dotProduct_comm]
    have s₁ : sym (-b) 0 = 0 := by simp [sym]
    rw [s₀, Complex.ofReal_zero] at h₁
    rw [s₁, Complex.ofReal_zero] at h₂
    simp only [ex, mul_zero, Complex.exp_zero, one_mul] at h₁ h₂
    have : (χ * χ') * Z.form j 0 = 1 * Z.form j 0 := by rw [one_mul]; nth_rw 2 [h₁]; rw [h₂]; ring
    exact mul_right_cancel₀ hj this
  funext x
  simp only [aux_sym_79, AuxNs6204.aux_decl_263]
  rw [aux_eq_lem_4206]
  have e₁ := plus (i 0) x
  have e₂ := minus (i 1) x
  have e₃ := plus (i 2) x
  have e₄ := minus (i 3) x
  calc ex ((sym b x : ℝ) : ℂ) ^ 4 * (Z.form (i 0) (x + b) * Z.form (i 1) (-(x + b)) *
        (Z.form (i 2) (x + b) * Z.form (i 3) (-(x + b))))
      = (ex ((sym b x : ℝ) : ℂ) * Z.form (i 0) (x + b)) * (ex ((sym b x : ℝ) : ℂ) * Z.form (i 1) (-(x + b))) *
        ((ex ((sym b x : ℝ) : ℂ) * Z.form (i 2) (x + b)) * (ex ((sym b x : ℝ) : ℂ) * Z.form (i 3) (-(x + b)))) := by
        ring
    _ = (χ * χ') ^ 2 * (Z.form (i 0) x * Z.form (i 1) (-x) * (Z.form (i 2) x * Z.form (i 3) (-x))) := by
        rw [e₁, e₂, e₃, e₄]; ring
    _ = _ := by rw [one, one_pow, one_mul]

theorem aux_lem_20929 {X : AuxNs3983 g k (SchemeGaloisNs.aux_sym_34 (e '' K))} (hX : Z.AuxNs3158 X) (i : Fin 4 → Fin m) :
    AuxNs3529 X.Ω X.lattice (2 ^ 2) (Z.aux_decl_263 i) := by
  refine ⟨by rw [hX.period]; exact_mod_cast aux_lem_31692 Z i, fun l hl => ?_⟩
  have : aux_sym_152 l ∈ X.auxDef_170 := (AuxNs3983.aux_iff_lem_123 (X := X)).2 ⟨l, hl, rfl⟩
  exact_mod_cast aux_eq_lem_10767 Z ((hX.periods _).1 this) i

theorem aux_ne_zero_lem_709 (a : V (Fin g)) : ∃ i, Z.aux_decl_263 i a ≠ 0 := by
  obtain ⟨j, hj⟩ := aux_ne_zero_lem_932 Z a
  obtain ⟨j', hj'⟩ := aux_ne_zero_lem_932 Z (-a)
  exact ⟨![j, j', j, j'], by simp [AuxNs6204.aux_decl_263, hj, hj']⟩

theorem complex_ne_zero_lem_11 {ι : Type} {s t x y : ι → ℂ} {κ : ℂ} (aux_sym_6518 : κ ≠ 0) (hx : ∃ i, x i ≠ 0)
    (hy : ∃ j, y j ≠ 0) (h : ∀ i j i' j', s i * t j * (s i' * t j') = κ * (x i * y j * (x i' * y j'))) :
    ∃ w : ℂ, w ≠ 0 ∧ ∀ i, s i = w * x i := by
  obtain ⟨i₀, hi₀⟩ := hx
  obtain ⟨j₀, aux_sym_1391⟩ := hy
  have st : s i₀ * t j₀ ≠ 0 := fun z => by
    have := h i₀ j₀ i₀ j₀
    rw [z, zero_mul, eq_comm] at this
    exact mul_ne_zero aux_sym_6518 (mul_ne_zero (mul_ne_zero hi₀ aux_sym_1391) (mul_ne_zero hi₀ aux_sym_1391)) this
  have t₀ : t j₀ ≠ 0 := right_ne_zero_of_mul st
  have s₀ : s i₀ ≠ 0 := left_ne_zero_of_mul st
  refine ⟨κ * (x i₀ * y j₀ * y j₀) / (s i₀ * t j₀ * t j₀),
    div_ne_zero (mul_ne_zero aux_sym_6518 (mul_ne_zero (mul_ne_zero hi₀ aux_sym_1391) aux_sym_1391)) (mul_ne_zero st t₀), fun i => ?_⟩
  have := h i j₀ i₀ j₀
  field_simp
  linear_combination this

theorem aux_eq_lem_13143 (b : aux_sym_9092 (Fin g)) : aux_sym_152 (-b) = -aux_sym_152 b := by ext <;> simp [aux_sym_152]

theorem complex_eq_lem_390 {X : AuxNs3983 g k (SchemeGaloisNs.aux_sym_34 (e '' K))} (hX : Z.AuxNs3158 X) (σ : SchemeGaloisNs.aux_sym_34 (e '' K))
    {a a' : aux_sym_9092 (Fin g)} (h : X.action σ a = a') :
    ∃ w : ℂ, ∀ i, σ.1 (Z.aux_decl_263 i (aux_sym_152 a)) = w * Z.aux_decl_263 i (aux_sym_152 a') := by
  have h₁ := (hX.action σ a a').1 h
  have h₂ := (hX.action σ (-a) (-a')).1 (by rw [QuotientAddGroup.mk_neg, map_neg, h, QuotientAddGroup.mk_neg])
  rw [aux_eq_lem_13143, aux_eq_lem_13143] at h₂
  obtain ⟨w, -, hw⟩ := complex_ne_zero_lem_35 Z h₁
  obtain ⟨w', -, hw'⟩ := complex_ne_zero_lem_35 Z h₂
  refine ⟨w ^ 2 * w' ^ 2, fun i => ?_⟩
  simp only [AuxNs6204.aux_decl_263, map_mul, hw, hw']
  ring

theorem aux_lem_157 {Γ : Subgroup (RingAut ℂ)} {X : AuxNs3983 g k Γ} {q : ℕ} {F : V (Fin g) → ℂ}
    (h : AuxNs3529 X.Ω X.lattice q F) : AuxNs6166 (2 * k) X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  let m : aux_sym_9092 (Fin g) := (fun i => l.1 i, fun i => l.2 i)
  have hm : m ∈ AuxStruct291 (Fin g) := ⟨fun i _ => ⟨l.1 i, by simp [m]⟩, fun i _ => ⟨l.2 i, by simp [m]⟩⟩
  have e : ((2 * k : ℕ) : ℝ) • aux_sym_5846 l = aux_sym_152 (2 • k • m) := by
    ext <;> simp [aux_sym_152, aux_sym_5846, m, mul_assoc]
  rw [e]
  exact h.2 _ (X.lattice.nsmul_mem (X.exponent m hm) 2)

theorem aux_sym_10934 {X : AuxNs3983 g k (SchemeGaloisNs.aux_sym_34 (e '' K))} (hX : Z.AuxNs3158 X) (σ : SchemeGaloisNs.aux_sym_34 (e '' K)) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ i, AuxNs2310 σ.1 (X.action σ) (Z.aux_decl_263 i) (d • Z.aux_decl_263 i) := by
  have key (i : Fin 4 → Fin m) : ∃ F', AuxNs3529 X.Ω X.lattice (2 ^ 2) F' ∧
      AuxNs2310 σ.1 (X.action σ) (Z.aux_decl_263 i) F' :=
    aux_lem_28993 σ two_ne_zero even_two (aux_lem_20929 Z hX i)
  choose P' hP' h_step_13564 using key
  have cross (x : V (Fin g)) (hx : IsRat x) (i i' : Fin 4 → Fin m) :
      P' i x * Z.aux_decl_263 i' x = P' i' x * Z.aux_decl_263 i x := by
    obtain ⟨a', rfl⟩ := aux_eq_lem_14071 hx
    obtain ⟨n, n₀, hn⟩ := X.aux_ne_zero_lem_470 a'
    obtain ⟨a, ha, hd⟩ := aux_mem_lem_1015 (X := X) σ (n := 2 * n) (by positivity) a'
    have act : X.action σ a = a' := by
      simpa [AuxNs3684] using AuxNs3983.AuxNs3684.aux_sym_339 (X := X) (by positivity) (one_dvd _) ha
    obtain ⟨w, hw⟩ := complex_eq_lem_390 Z hX σ act
    rw [← aux_eq_lem_2603 (hP' i) (h_step_13564 i) n₀ (hd n hn) ha, ← aux_eq_lem_2603 (hP' i') (h_step_13564 i') n₀ (hd n hn) ha,
      hw, hw]
    ring
  obtain ⟨d, hd⟩ := AuxNs6166.aux_lem_243 X.aux_sym_5808 (mul_ne_zero two_ne_zero X.ne_zero)
    (fun i => aux_lem_157 (aux_lem_20929 Z hX i)) (fun i => aux_lem_157 (hP' i)) (aux_ne_zero_lem_709 Z) cross
  refine ⟨d, fun d₀ => ?_, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := aux_ne_zero_lem_709 Z 0
    have z := aux_iff_lem_1831 (hP' i) (h_step_13564 i) (a := 0) (a' := 0) (by simp)
    rw [aux_eq_zero_lem_1114, hd, d₀, zero_smul] at z
    exact hi (z.1 rfl)
  · have := h_step_13564 i
    rwa [hd, Pi.smul_apply] at this

theorem aux_lem_17551 {X : AuxNs3983 g k (SchemeGaloisNs.aux_sym_34 (e '' K))} (hX : Z.AuxNs3158 X) {σ : SchemeGaloisNs.aux_sym_34 (e '' K)}
    {a a' : V (Fin g)} (h : X.auxDef_8468 σ a a') : Z.AuxNs3684 σ.1 a a' := by
  obtain ⟨d, d₀, hd⟩ := aux_sym_10934 Z hX σ
  obtain ⟨κ, aux_sym_6518, hκ⟩ := h 2 two_ne_zero even_two
  have e₁ (i : Fin 4 → Fin m) : σ.1 (Z.aux_decl_263 i a) = κ * d * Z.aux_decl_263 i a' := by
    rw [hκ _ _ (aux_lem_20929 Z hX i)
      ((matrixSubmoduleComplexDef_3 X.Ω X.lattice (2 ^ 2)).smul_mem d (aux_lem_20929 Z hX i)) (hd i), Pi.smul_apply,
      smul_eq_mul, mul_assoc]
  obtain ⟨w, w₀, hw⟩ := complex_ne_zero_lem_11 (s := fun j => σ.1 (Z.form j a)) (t := fun j => σ.1 (Z.form j (-a)))
    (x := (Z.form · a')) (y := (Z.form · (-a'))) (mul_ne_zero aux_sym_6518 d₀) (aux_ne_zero_lem_932 Z a')
    (aux_ne_zero_lem_932 Z (-a')) fun i j i' j' => by
      simpa [AuxNs6204.aux_decl_263, map_mul] using e₁ ![i, j, i', j']
  exact of_complex_lem_650 Z w₀ hw

end AuxNs1616

open AuxNs1616 in
theorem aux_sym_5679 : AuxNs3075 → AuxNs648 → AuxNs3325 → AuxNs1616 := by
  intro _ hex h_step_51652 K _ A e m c U t u _ k Z X hX
  refine ⟨⟨two_ne_zero, even_two, aux_lem_20929 Z hX, ⊤, by simp, fun σ _ => aux_sym_10934 Z hX σ⟩,
    aux_ne_zero_lem_709 Z, fun σ a a' => ⟨aux_lem_17551 Z hX, fun h => ?_⟩⟩
  obtain ⟨a'', h''⟩ := hex _ _ _ X σ a
  refine ((h_step_51652 _ _ _ X σ).1 a a'' a a' h'' (by simp)).2 ?_
  rw [hX.periods, map_sub, sub_eq_zero]
  exact aux_sym_3628.ext (h.trans (aux_lem_17551 Z hX h'').symm)

end AuxNs4304.AuxNs98
