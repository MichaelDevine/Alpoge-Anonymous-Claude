import Proofs.MvPolynomial.MvpolyPolyMatrixEq67
import Proofs.MvPolynomial.MvpolyMatrixFinrank21
import Proofs.Matrix.MatrixDetSubmoduleNeZero18
import Proofs.IntermediateField.IntermediateFieldFinrankRingHom6

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.J
open Matrix Complex Filter Topology Metric aux_sym_2281.B aux_sym_6671.aux_sym_10665 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_2902.Ab aux_sym_6671.aux_sym_7103.P
open aux_sym_6671.W (aux_decl_266 aux_decl_190 Int AuxNs292 auxDef_194 aux_sym_8415 auxDef_2239 AuxStruct50 AuxNs79 aux_sym_2804 AuxNs5263 aux_sym_995 aux_sym_4831 aux_sym_10481 aux_sym_3402 aux_sym_816 aux_sym_1372 matrixDef_334)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_2902.MvpolyMatrixNs39 (aux_sym_7230 aux_sym_911)
open aux_sym_6671.N.MatrixDetNs5 (subalgebraComplexAnalyticDef_2)
open MvPolynomial (eval aeval IsHomogeneous)
open aux_sym_9078.aux_sym_3096
variable {D : AuxStruct54} {M k w j : ℕ} {f : aux_sym_3583 D.n ℝ → ℂ} {Γ : Subgroup (aux_sym_5527 D.n)} {κ : Type}

theorem aux_sym_773 : aux_sym_4831 D (aux_sym_1372 1) = D.X := Set.ext fun y => and_iff_left (by
  rw [aux_sym_1372, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec])
theorem aux_iff_lem_1079 : aux_sym_4509 D Γ 1 k f ↔ f ∈ D.aux_sym_4913 ∧ AuxStruct23.aux_sym_4778 D Γ k f := by
  simp only [aux_sym_4509, aux_sym_10278.AuxNs462, aux_sym_773, mul_one, one_mul, forall_const]; rfl
theorem aux_lem_6526 (h : D.AuxStruct153 M k f) : aux_sym_4509 D (D.aux_sym_5807 M ⊓ D.aux_sym_5807 3) 1 k f := aux_iff_lem_1079.2 ⟨h.1, fun γ i => h.2 γ i.1⟩
theorem aux_sym_5190 (lv : F.aux_sym_3085) (p : 0 < M) : AuxNs5727 D (D.aux_sym_5807 M ⊓ D.aux_sym_5807 3) (M ^ D.n ^ 2) := by
  haveI : NeZero M := ⟨p.ne'⟩
  have e : D.aux_sym_5807 M ⊓ D.aux_sym_5807 3 = (GeneralLinearGroup.map (Int.castRingHom (ZMod M))).ker ⊓ D.aux_sym_5807 3 := Subgroup.ext fun γ =>
    and_congr_left fun i => ((lv D M).1 γ).trans ((and_iff_right (aux_sym_298.aux_sym_9507.aux_lem_7335 i)).trans (aux_sym_2902.aux_lem_1067.trans (by
      rw [Matrix.map_one _ (map_zero _) (map_one _)]; exact ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩)))
  rw [AuxNs5727, e, Subgroup.inf_relIndex_right, Subgroup.relIndex_ker]
  refine ⟨inf_le_right, Nat.card_pos, (Nat.card_le_card_of_injective (β := Fin D.n → Fin D.n → ZMod M) (fun g => g.1.1)
    fun _ _ h => Subtype.ext (Units.ext h)).trans_eq ?_⟩
  simp [← pow_mul, sq]
theorem aux_sym_7269 {D₀ : AuxStruct54} {ι N X} (h : aux_sym_6058 D₀) (b : aux_sym_8415 D₀ D ι N X) : aux_sym_6058 D := by
  by_contra H
  obtain ⟨ω, a, q⟩ := h
  obtain ⟨l, hl⟩ := ι.mulVecLin.exists_leftInverse_of_injective (Submodule.finrank_eq_zero.1 (by
    have := ι.mulVecLin.finrank_range_add_finrank_ker
    rw [show Module.finrank ℚ (LinearMap.range ι.mulVecLin) = D₀.n from b.2.1, Module.finrank_fin_fun] at this
    omega))
  have aux_sym_6786 : ∀ v, ∃ x, ι *ᵥ x = v := fun v => (b.2.2.2.2.2.trans (Submodule.span_le (p := LinearMap.range ι.mulVecLin).2 (by
    rintro _ ⟨ω, x, a, rfl⟩
    by_contra n
    exact H ⟨ω, a, fun q e => n ⟨q • x, by simp [e, smul_mulVec]⟩⟩))) trivial
  have e1 : LinearMap.toMatrix' l * ι = 1 := ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]; exact LinearMap.congr_fun hl x
  generalize LinearMap.toMatrix' l = ι' at e1
  refine H ⟨ι * ω * ι', fun z => ext_iff_mulVec.2 fun v => ?_, fun r e => q r ?_⟩
  · obtain ⟨z, rfl⟩ := aux_sym_6786 z
    obtain ⟨v, rfl⟩ := aux_sym_6786 v
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← b.2.2.1, Matrix.mul_assoc, ← Matrix.mul_assoc ι', e1, one_mul,
      Matrix.mul_assoc (ad _ _ _), Matrix.mul_assoc _ ι', e1, Matrix.mul_one, ← Matrix.mul_assoc, ← b.2.2.1, Matrix.mul_assoc,
      Matrix.mul_assoc, a z]
  · have := congrArg (ι' * · * ι) e
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc ι' ι, e1, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      using this
theorem aux_lem_1535 {s : aux_sym_3583 D.n ℝ → κ → ℂ} (h : ∀ i, D.AuxStruct153 M w (s · i)) {Q : MvPolynomial κ ℂ} (q : Q.IsHomogeneous j) :
    D.AuxStruct153 M (w * j) fun y => eval (s y) Q :=
  ⟨aux_sym_911 (𝓜 := aux_sym_10006 D) (fun i => (h i).1) Q, fun γ a y b => by
    beta_reduce
    rw [show s (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ w • s y from funext fun i => (h i).2 γ a y b, aux_sym_4804.aux_lem_5346 q, pow_mul]; rfl⟩
theorem aux_sym_10982 {A : Type} {X : Set A} {r : ℕ} {s : A → κ → ℂ} {z : A → Fin r → ℂ} {f : A → ℂ} (h : Int X Set.univ (j * k) f s)
    (b : ∀ Q : MvPolynomial κ ℂ, Q.IsHomogeneous j → ∃ b, ∀ y ∈ X, eval (s y) Q = b ⬝ᵥ z y) : Int X Set.univ k f z := by
  obtain ⟨P, p1, p2, aux_sym_838⟩ := h
  have : ∀ m, ∃ Q : MvPolynomial (Fin r) ℂ, (m = P.natDegree → Q = 1) ∧ Q.IsHomogeneous ((P.natDegree - m) * k) ∧
      ∀ y ∈ X, eval (z y) Q = eval (s y) (P.coeff m) := fun m => by
    rcases eq_or_ne m P.natDegree with rfl | n
    · exact ⟨1, fun _ => rfl, by simpa using MvPolynomial.isHomogeneous_one _ _, by simp [p1.coeff_natDegree]⟩
    have := (AuxNs317.submodule_complex_eq_lem_9 (fun i (x : X) => s x i) _).le ⟨_, (p2 m).1, rfl⟩
    rw [mul_left_comm, pow_mul] at this
    obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := (AuxNs317.submodule_complex_eq_lem_9 (fun i (x : X) => z x i) _).ge (pow_le_pow_left' ((AuxNs317.submodule_complex_eq_lem_9 _ j).ge.trans (by
      rintro _ ⟨Q, q, rfl⟩
      obtain ⟨b, hb⟩ := b Q q
      exact (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨b, funext fun x => (Finset.sum_apply _ _ _).trans
        ((hb x x.2).symm.trans (AuxNs317.aeval_eval_eq_of_mvpoly_lem_33 (fun i (x : X) => s x i) Q x).symm)⟩)) _ this)
    exact ⟨Q, fun e => (n e).elim, aux_sym_1323, fun y m => (AuxNs317.aeval_eval_eq_of_mvpoly_lem_33 (fun i (x : X) => z x i) Q ⟨y, m⟩).symm.trans
      ((congrFun aux_sym_1492 ⟨y, m⟩).trans (AuxNs317.aeval_eval_eq_of_mvpoly_lem_33 (fun i (x : X) => s x i) _ ⟨y, m⟩))⟩
  choose Q aux_sym_1323 aux_sym_1492 aux_sym_4257 using this
  have c : ∀ m, (∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (Q i)).coeff m =
      if m ≤ P.natDegree then Q m else 0 := fun m => by
    simp [Polynomial.coeff_monomial, Nat.lt_succ_iff]
  generalize ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (Q i) = P' at c
  have d1 : P'.natDegree ≤ P.natDegree := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun m q => (c m).trans (if_neg q.not_ge)
  have d2 : P'.coeff P.natDegree = 1 := (c _).trans ((if_pos le_rfl).trans (aux_sym_1323 _ rfl))
  have d := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero d1 (d2.trans_ne one_ne_zero)
  refine ⟨P', Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ d1 d2, fun m => ⟨?_, fun _ => trivial⟩, fun y m => ?_⟩
  · rw [c, d]; split_ifs; exacts [aux_sym_1492 m, MvPolynomial.isHomogeneous_zero _ _ _]
  · rw [← aux_sym_838 y m, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, d]
    exact Finset.sum_congr rfl fun i q => by rw [c, if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 q)), aux_sym_4257 i y m]
theorem compact_norm_le_lem_2 (cn : auxDef_10560) {ζ : aux_sym_3583 D.n ℝ → ℝ} (b : aux_sym_5701 D k f) {a e : ℕ} (q : k * a = w * e) (e0 : e ≠ 0) (h : ∀ C : ℝ, ∃ K ⊆ D.X, IsCompact K ∧
    ∀ y ∈ D.X \ aux_sym_1032 (D.aux_sym_5807 M) K, C ≤ ζ y * √(aux_decl_156 D y ^ w)) {ε : ℝ} (p : 0 < ε) : ∃ K ⊆ D.X, IsCompact K ∧
      ∀ y ∈ D.X \ aux_sym_1032 (D.aux_sym_5807 M) K, ‖f y‖ ^ a ≤ ε * ζ y ^ e := by
  obtain ⟨C, hC⟩ := b
  obtain ⟨_, _, c0, -⟩ := (cn D).2.2.2.2
  obtain ⟨K, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := h (1 + (1 + |C| ^ a) / ε)
  refine ⟨K, aux_sym_5336, aux_sym_5555, fun y m => ?_⟩
  have g := (c0 y m.1).1
  have h1 : ‖f y‖ ^ a * √(aux_decl_156 D y ^ w) ^ e ≤ 1 + |C| ^ a := abs_le_of_sq_le_sq' (by
    rw [mul_pow, pow_right_comm, pow_right_comm _ e, Real.sq_sqrt (by positivity), ← pow_mul _ w, ← q, pow_mul, ← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) ((hC y m.1).trans (le_abs_self C)) a).trans (by nlinarith [pow_nonneg (abs_nonneg C) a]))
      (by positivity) |>.2
  have h2 := (le_self_pow₀ (le_add_of_nonneg_right (by positivity)) e0).trans (pow_le_pow_left₀ (by positivity) (aux_sym_3657 y m) e)
  refine le_of_mul_le_mul_right (h1.trans ?_) (by positivity)
  rw [mul_assoc, ← mul_pow, ← div_le_iff₀' p]
  linarith
theorem aux_eq_lem_11425 (ch : N.aux_sym_8136) (aux_sym_10256 : F.aux_sym_3740) (c : AuxStruct68 D) : aux_decl_190 D = c.N := by
  rw [← AuxNs317.aux_eq_lem_6733 ch aux_sym_10256 c, AuxStruct54.aux_sym_5355, AuxNs317.aux_lem_29828, top_inf_eq]; rfl
theorem complex_lt_of_norm_lem (lv : F.aux_sym_3085) (fs : aux_sym_6529.matrixComplexNormDef_4) (p : 0 < M) (d : 3 ∣ M) (aux_sym_6643 : 0 < w) {r : ℕ} {z : aux_sym_3583 D.n ℝ → Fin r → ℂ} (a : ∀ i, D.AuxStruct153 M w (z · i))
    (b : ∀ k f, D.AuxStruct153 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) : ∃ s : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D + 1) → ℂ,
      (∀ i, D.AuxStruct153 M w (s · i)) ∧ AuxNs292 D.X s ∧ (∀ Γ Y k f, AuxNs5727 D Γ Y → aux_sym_4509 D Γ 1 (w * k) f → Int D.X Set.univ k f s) ∧
        ∀ M' k f, 0 < M' → D.AuxStruct153 M' (w * k) f → Int D.X Set.univ k f s := by
  obtain ⟨A, h1, h2⟩ := fs D M w r z p d aux_sym_6643 a b
  exact ⟨fun x => A *ᵥ z x, fun i => ⟨aux_sym_5526 Finset.univ fun j => (aux_sym_10006 D).smul_mem (a j).1 (A i j), fun γ q y m => by
    beta_reduce
    rw [show z (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ w • z y from funext fun j => (a j).2 γ q y m, mulVec_smul]; rfl⟩, h1, h2,
      fun M' k f p q => h2 _ _ k f (aux_sym_5190 lv p) (aux_lem_6526 q)⟩

theorem aux_sym_240 (ch : N.aux_sym_8136) (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (cn : auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_10261 : auxDef_369) (bp : auxDef_6114)
    (fs : aux_sym_6529.matrixComplexNormDef_4) (aux_sym_641 : auxDef_1437) (aux_sym_3011 : auxDef_8152) (aux_sym_9439 : auxDef_10271) (pr : compactDef_4) : auxDef_4593 := by
  intro w₀ p₀ D₀ y₀ t₀ aux_sym_1945 n
  obtain ⟨c₁, H₁⟩ := bp n
  obtain ⟨c₂, H₂⟩ := aux_sym_641 n
  obtain ⟨c₃, H₃⟩ := aux_sym_9439 D₀ aux_sym_1945.aux_sym_10990.1 n
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_pos p₀ c₂.succ_pos).ne'
  obtain ⟨e, he⟩ : aux_sym_5800 fun W => W ^ c₁ * (j + 1) + W ^ c₃ * (W ^ n ^ 2 * (W ^ c₁ * (j + 1) + 1) ^ n) := by pb
  refine ⟨e, (), trivial, fun D ι X t aux_sym_2891 hn aux_sym_10091 _ M p d => ?_⟩
  obtain ⟨c, -⟩ := aux_sym_1771 D
  obtain ⟨w, r₁, aux_sym_6643, aux_sym_3055, z₁, f₁, b₁⟩ := H₁ D X hn aux_sym_2891 aux_sym_10091.2.2.2.2.1 M p d
  obtain ⟨s, s1, -, -, s2⟩ := complex_lt_of_norm_lem lv fs p d aux_sym_6643 f₁ b₁
  replace H₂ := H₂ D X hn aux_sym_2891 aux_sym_10091.2.2.2.2.1 M w s p d aux_sym_6643 s1 (fun k f => s2 M k f p) (w * (j + 1)) (by
    rw [← hj, mul_comm]; exact Nat.mul_le_mul_left _ (c₂.le_succ.trans (Nat.le_mul_of_pos_left _ p₀)))
  replace H₃ := fun M' k n f p (a : ∀ i, D.AuxStruct153 M' k (f i)) => H₃ D ι X _ _ k n f aux_sym_2891 hn aux_sym_10091 (aux_sym_5190 lv p) fun i => aux_lem_6526 (a i)
  replace he := he (X + M + 2) (by omega)
  have aux_sym_9616 : (X + 2) ^ c₃ ≤ (X + M + 2) ^ c₃ := Nat.pow_le_pow_left (by omega) _
  refine ⟨w * (j + 1), hj ▸ ⟨w * c₂.succ, by ring⟩, fun r z li ⟨f₂, sp⟩ => ?_⟩
  have aux_sym_2416 : 0 < w * (j + 1) := by positivity
  have pr := fun β J b => pr D M _ r z β J p d f₂ b
  have aux_sym_490 : ∀ k f, D.AuxStruct153 M (w * (j + 1) * k) f → ∃ C' : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C' * ‖z y‖ ^ k := fun k f a => by
    obtain ⟨C, hC⟩ := b₁ _ f (mul_assoc w _ k ▸ a)
    choose b hb using fun i => sp _ (mul_comm (j + 1) w ▸ aux_lem_8273 (f₁ i) (j + 1))
    refine ⟨|C| * (r * ‖b‖) ^ k, fun y m => (hC y m).trans ?_⟩
    rw [mul_assoc, ← mul_pow, pow_mul]
    refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity) (abs_nonneg C)
    have e := Real.rpow_inv_natCast_pow (x := r * ‖b‖ * ‖z y‖) (by positivity) j.succ_ne_zero
    refine le_of_le_of_eq (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      le_of_pow_le_pow_left₀ j.succ_ne_zero (by positivity) ?_) _) e
    rw [e, ← norm_pow, show z₁ y i ^ j.succ = _ from hb i y m]
    exact (norm_sum_le_of_le _ fun l _ => norm_mul_le_of_le ((norm_le_pi_norm _ l).trans (norm_le_pi_norm b i))
      (norm_le_pi_norm _ l)).trans_eq (by simp [mul_assoc])
  have one : D.aux_sym_8435 fun _ => 1 := ((aux_sym_10006 D).one_mem).1
  refine ⟨⟨aux_sym_2891, p, d, aux_sym_2416, le_trans (add_le_add (Nat.mul_le_mul_right _ aux_sym_3055) ((H₃ M _ r _ p f₂ li).trans ?_)) he⟩, f₂,
    fun y m y' m' ⟨u, u0, hu⟩ => ?_, fun β b y m => aux_sym_357 (fun i => Fin.cons (z y i) fun p => aux_decl_266 D (β p) (z · i) y) fun u q => ?_,
    fun M' k f p a => aux_sym_10982 (s2 M' _ f p (mul_assoc w _ k ▸ a)) fun Q q => sp _ (aux_lem_1535 s1 q), fun M' k n f p a l =>
      (H₃ M' k n f p a l).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (aux_sym_9616.trans (le_trans (le_add_left
        (Nat.le_mul_of_pos_right _ (by positivity))) he)))), fun β J ε q b => compact_norm_le_lem_2 cn (pr β J b).2.1 (mul_comm _ _) (Nat.succ_ne_zero _)
          (fun C => (pr β J b).2.2 C aux_sym_2416 aux_sym_490) q, fun y m => ?_, fun k f g φ a b o q => or_iff_not_imp_left.2 fun n => ?_⟩
  · rw [mul_assoc]
    exact Nat.mul_le_mul aux_sym_9616 (Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_left hn 2))) ((Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_right _ aux_sym_3055)) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) ((Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)))))
  · have t : ∀ f, D.AuxStruct153 M (w * (j + 1)) f → f y' = u * f y := fun f a => by
      obtain ⟨b, hb⟩ := sp f a
      rw [hb y m, hb y' m', hu, dotProduct_smul, smul_eq_mul]
    have n := aux_sym_3038 aux_sym_10261 p d (fun k f => s2 M k f p) m
    obtain ⟨i, hi⟩ := Function.ne_iff.1 n
    have e : s y = (s y' i ^ j / (u * s y i ^ j)) • s y' := funext fun l => by
      have := t _ (by rw [mul_add_one, mul_comm]; exact aux_lem_6664 (aux_lem_8273 (s1 i) j) (s1 l))
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero u0 (pow_ne_zero _ hi))]
      linear_combination -this
    obtain ⟨f, a, -, b, -, q⟩ := H₂ y m _ one
    exact (q y' m' ⟨_, fun z => n (by rw [e, z, zero_smul]), e⟩).resolve_left ((t f a).trans_ne (by rwa [b, mul_one]))
  · choose v aux_sym_6589 using fun p => aux_sym_298.MatrixDetNs28.aux_decl_369 c hc ce (β p)
    replace aux_sym_6589 := fun p => (aux_sym_6589 p).trans (b.2 p)
    obtain ⟨m1, -⟩ := c.bij.2 y m
    have o := c.op.1.eventually_mem m1
    have k : ∀ g, D.aux_sym_8435 g → g y * u 0 + ∑ p, fderiv ℂ (fun v => g (c.pt v)) (c.cd y) (v p) * u p.succ = 0 := fun g aux_sym_9350 => by
      obtain ⟨f, a, -, e1, e2, -⟩ := H₂ y m g aux_sym_9350
      obtain ⟨l, hl⟩ := sp f a
      have aux_sym_7858 : ∀ p, fderiv ℂ (fun v => g (c.pt v)) (c.cd y) (v p) = ∑ i, l i * aux_decl_266 D (β p) (z · i) y := fun p => by
        rw [← aux_eq_lem_3546 c aux_sym_9350 m, aux_sym_6589, ← e2 _ (b.2 p), ← aux_sym_6589, aux_eq_lem_3546 c a.1.1 m, ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
          (((aux_sym_8271 c).1 (f₂ i).1.1).differentiableAt (c.op.1.mem_nhds m1)).hasFDerivAt.const_mul (l i)).congr_of_eventuallyEq
            (f₁ := fun v => f (c.pt v)) (o.mono fun x h => hl _ (c.bij.1 x h).1)).fderiv, ContinuousLinearMap.sum_apply]
        exact Finset.sum_congr rfl fun i _ => congrArg (l i * ·) (aux_eq_lem_3546 c (f₂ i).1.1 m _).symm
      simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at q
      simp only [← e1, hl y m, aux_sym_7858, dotProduct, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, ← mul_add, q, mul_zero]
    have u0 : u 0 = 0 := by simpa using k _ one
    refine funext (Fin.cases u0 (Fintype.linearIndependent_iff.1 b.1 _ ?_))
    have : ∑ p : Fin (aux_decl_190 D), u p.succ • v p = 0 := funext fun i => by
      have e : ∀ x ∈ c.Ω, c.cd (c.pt x) i = x i := fun x h => congrFun (c.bij.1 x h).2 i
      have := k (c.cd · i) ((aux_sym_8271 c).2 ((differentiable_apply i).differentiableOn.congr e))
      rw [((hasFDerivAt_apply i _).congr_of_eventuallyEq (f₁ := fun v => c.cd (c.pt v) i) (o.mono e)).fderiv] at this
      simpa [u0, mul_comm] using this
    simpa only [mulVec_sum, mulVec_smul, aux_sym_6589, mulVec_zero] using congrArg (c.B *ᵥ ·) this
  · obtain ⟨f, a, b, e, -⟩ := H₂ y m _ one
    obtain ⟨l, hl⟩ := sp f a
    have n := (hl y m).symm.trans_ne (e.trans_ne one_ne_zero)
    obtain ⟨i, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    refine ⟨l, n, fun ε q => (compact_norm_le_lem_2 cn b (a := 1) (e := 1) rfl one_ne_zero (fun C => (pr (c.B.col ∘ Fin.cast (aux_eq_lem_11425 ch aux_sym_10256 c)) (fun _ => i)
      ⟨(mulVec_injective_iff.1 c.op.2.2.2.1).comp _ (Fin.cast_injective _), fun p => funext fun a =>
        congrFun₂ c.op.2.2.2.2 a _⟩).2.2 C aux_sym_2416 aux_sym_490) q).imp fun K h => ⟨h.1, h.2.1, fun x m => ?_⟩⟩
    simpa only [pow_one, hl x m.1] using h.2.2 x m
  · obtain ⟨r, θ, 𝒯, b'⟩ := aux_sym_10261 D M p d
    obtain ⟨k', -, aux_sym_4002⟩ := b'.full
    have := aux_iff_lem_1079.1 (aux_sym_3011 D _ _ 0 k f g φ aux_sym_2891 (aux_sym_7269 aux_sym_1945.aux_sym_10990.2.1 aux_sym_10091) (aux_sym_5190 lv p) (aux_lem_6526 ((zero_add k).symm ▸ a)) (aux_lem_6526 b)
      (by simpa using n) o q)
    obtain ⟨P, p1, p2⟩ := (aux_sym_4002 0 φ).1 ⟨this.1, fun γ i => this.2 γ ⟨i, aux_sym_2902.aux_sym_10111 d i⟩⟩
    have e : ∀ y ∈ D.X, φ y = eval 0 P := fun y m => by
      rw [p2 y m, ← zero_smul ℂ (θ y), aux_sym_4804.aux_lem_5346 p1, pow_zero, one_mul]
    exact fun y m => (e y m).trans (e _ aux_sym_4150).symm

end aux_sym_6671.aux_sym_10278.J
