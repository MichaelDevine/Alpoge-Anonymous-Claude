import Proofs.Matrix.MatrixSubmoduleLinearMap109
import Proofs.MvPolynomial.MvpolyMatrixSubgroup23

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs165
open Matrix Set aux_sym_6671.AuxStruct23 aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6279
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (AuxNs823)
open aux_sym_6671.aux_sym_10665 (aux_sym_364 aux_sym_5701)
variable {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {ι : Type} [Fintype ι] {u : aux_sym_3583 D.n ℝ → ι → ℂ} {k : ℕ}

theorem le_of_complex_lem_95 {K d} {x : ι → ℂ} (h : aux_sym_8668 K d x) (e : ℕ) : (d + 2) ^ e ≤ (d + 1) ^ (2 * e) := by
  obtain ⟨Q, a, b⟩ := h
  obtain ⟨w, c, -⟩ := b (RingEquiv.refl ℂ) fun _ _ => rfl
  have := (Finset.card_pos.2 ⟨w, c⟩).trans_le a
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) e
theorem aux_lem_9933 {K d} {x y : ι → ℂ} (h : aux_sym_8668 K d x) (h' : aux_sym_8668 K d y) : aux_sym_8668 K (d * d) fun p : ι × ι => x p.1 * y p.2 := by
  classical
  obtain ⟨Q, a, b⟩ := h
  obtain ⟨R, a', b'⟩ := h'
  refine ⟨(Q ×ˢ R).image fun w p => w.1 p.1 * w.2 p.2, Finset.card_image_le.trans ((Finset.card_product _ _).le.trans
    (Nat.mul_le_mul a a')), fun σ f => ?_⟩
  obtain ⟨_, c, s, s0, rfl⟩ := b σ f
  obtain ⟨_, c', t, t0, rfl⟩ := b' σ f
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product c c'), s * t, mul_ne_zero s0 t0, funext fun p => by
    simp [mul_mul_mul_comm]⟩
variable (v : aux_sym_6649)
include v
omit [Fintype ι] in
theorem aux_lem_27109 {E : AuxStruct54} {e : Fin D.n ⊕ Fin D.n ≃ Fin E.n} (h : auxDef_688 e) {Δ} (g : subgroupDef_35 e Γ Γ Δ) (c : AuxNs6671 D Γ k u) :
    AuxNs6671 E Δ k (aux_sym_2838 e u u) := by
  refine ⟨fun p => ⟨mul_mem (show _ ∈ aux_sym_5355 E from mem_of_complex_lem_82 h v.ch (c.aux_sym_5355 p.1).1) (mem_of_complex_lem_200 h v.ch (c.aux_sym_5355 p.2).1),
    fun γ m z a => ?_⟩, fun z a o => ?_, fun z a z' a' ⟨s, s0, o⟩ => ?_⟩ <;> obtain ⟨x, y, rfl⟩ := aux_sym_1815 e z <;>
    obtain ⟨a, b⟩ := (aux_iff_lem_1557 h x y).1 a
  · obtain ⟨α, i, β, j, rfl⟩ := (g γ).1 m
    simp only [aux_eq_lem_1239, eq_of_complex_lem_867, aux_sym_364, aux_lem_32126, complex_eq_lem_499 h v.ch a b]
    exact (congrArg₂ _ ((c.aux_sym_5355 p.1).2 α i x a) ((c.aux_sym_5355 p.2).2 β j y b)).trans (by rw [mul_pow, mul_mul_mul_comm]; rfl)
  · obtain ⟨i, p⟩ := Function.ne_iff.1 (c.ne x a)
    obtain ⟨j, q⟩ := Function.ne_iff.1 (c.ne y b)
    exact mul_ne_zero p q ((eq_of_complex_lem_867 u u (i, j)).symm.trans (congrFun o _))
  · obtain ⟨x', y', rfl⟩ := aux_sym_1815 e z'
    obtain ⟨a', b'⟩ := (aux_iff_lem_1557 h x' y').1 a'
    have o : ∀ i j, u x' i * u y' j = s * (u x i * u y j) := fun i j => by simpa only [eq_of_complex_lem_867, Pi.smul_apply, smul_eq_mul] using congrFun o (i, j)
    obtain ⟨i₀, p⟩ := Function.ne_iff.1 (c.ne x' a')
    obtain ⟨j₀, q⟩ := Function.ne_iff.1 (c.ne y' b')
    obtain ⟨α, i, _, rfl, rfl⟩ := c.sep x a x' a' (aux_lem_3815 (c.ne x a) (c.ne x' a') fun i j => mul_right_cancel₀ q (by
      linear_combination u x i * o j j₀ - u x j * o i j₀))
    obtain ⟨β, j, _, rfl, rfl⟩ := c.sep y b y' b' (aux_lem_3815 (c.ne y b) (c.ne y' b') fun i j => mul_right_cancel₀ p (by
      linear_combination u y i * o i₀ j - u y j * o i₀ i))
    exact ⟨_, (g _).2 ⟨α, i, β, j, rfl⟩, _, rfl, (aux_eq_lem_1239 _ _ _ _).symm⟩
theorem aux_sym_369 (aux_sym_10648 : AuxNs6120) (ms : auxDef_2683) (aux_sym_4045 : auxDef_6583) {S : aux_sym_10109} (aux_sym_822 : aux_sym_7375 S) (ar : AuxNs326 D.L D.y₀ Γ) (c : AuxNs6671 D Γ k u)
    (s : Finset ℂ) : ∃ e : ℕ, ∀ d, ∀ x ∈ D.X, ∀ φ, matrixSubmoduleDef_13 D.L D.L (D.aux_decl_364 x) φ → aux_sym_4062 φ *ᵥ x ∈ D.X → aux_sym_8668 s d (u x) →
      aux_sym_8668 s d (u (aux_sym_4062 φ *ᵥ x)) → ∃ N : ℕ, 0 < N ∧ N ≤ (d + 2) ^ e ∧ ∀ a, aux_sym_7755 a ∈ D.aux_decl_364 x → ∃ b, (N : ℚ) • φ *ᵥ aux_sym_7755 a = aux_sym_7755 b := by
  obtain ⟨E, e, h⟩ := aux_decl_266 D D
  obtain ⟨Δ, g, b⟩ := aux_exists_lem_158 h v ar ar
  obtain ⟨m, ga⟩ := aux_sym_7594 v aux_sym_10648 b (aux_lem_27109 v h g c) ms aux_sym_822 s
  obtain ⟨l, aux_sym_4045⟩ := aux_sym_4045 D D E e h
  obtain ⟨r, hr⟩ := aux_sym_5562.aux_decl_11 (((Polynomial.X * Polynomial.X + 2) ^ m + 2) ^ l)
  refine ⟨r, fun d x i φ p j q q' => ?_⟩
  have z := (aux_iff_lem_1557 h _ _).2 ⟨i, j⟩
  obtain ⟨γ, o, t⟩ := ga (d * d) _ z ((funext (eq_of_complex_lem_867 u u)).symm ▸ aux_lem_9933 q q')
  rw [aux_eq_lem_4801 v (aux_mem_lem_1826 v.lv (b.1 γ o)) z] at t
  obtain ⟨α, -, β, -, rfl⟩ := (g γ).1 o
  have aux_sym_5336 : E.aux_decl_364 (aux_sym_5035 e x (aux_sym_4062 φ *ᵥ x)) ≤ (D.aux_decl_364 x).map ((linearMapDef_122 ℚ e).comp (LinearMap.id.prod φ.mulVecLin)) := aux_le_lem_7911 ⟨z, by
    rintro _ ⟨a, w, rfl⟩ _ ⟨a', w', rfl⟩
    exact ⟨_, (L.aux_lem_32166 i).2.1 a w a' w', (congrArg (aux_sym_5035 e _) (p a w a' w')).trans (aux_eq_lem_15649 h _ _ _ _).symm⟩,
    L.aux_lem_33201.2 fun ψ => ⟨_, L.aux_lem_33201.1 (L.aux_lem_32166 i).2.2 ψ, (congrArg (aux_sym_5035 e _) (L.eq_of_matrix_linear_map_lem_13 ψ φ x).symm).trans (eq_of_linear_map_lem_25 ψ).symm⟩⟩
  have aux_sym_5555 : ∀ a b, aux_sym_5088 (aux_sym_352 e α β) *ᵥ aux_sym_5035 e a b = aux_sym_5035 e (aux_sym_5088 α *ᵥ a) (aux_sym_5088 β *ᵥ b) := fun a b => by rw [aux_sym_5088, aux_lem_32126, aux_eq_lem_2886]; rfl
  have aux_sym_3657 : ∀ (γ : aux_sym_5527 D.n) a, aux_sym_5088 γ⁻¹ *ᵥ aux_sym_5088 γ *ᵥ a = a := fun γ a => by
    rw [mulVec_mulVec, show aux_sym_5088 γ⁻¹ * aux_sym_5088 γ = 1 from (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans (by
      rw [Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]), one_mulVec]
  have aux_sym_9236 : ∀ b, aux_sym_297 e 0 b ∈ (E.aux_decl_364 (aux_sym_5035 e x (aux_sym_4062 φ *ᵥ x))).map (aux_sym_5088 (aux_sym_352 e α β)).mulVecLin → b = 0 := fun b ⟨w, aux_sym_3055, aux_sym_2416⟩ => by
    obtain ⟨a, -, rfl⟩ := aux_sym_5336 aux_sym_3055
    obtain ⟨aux_sym_2778, y2⟩ := (aux_iff_lem_1301 _ _ _ _).1 ((aux_sym_5555 a (φ *ᵥ a)).symm.trans aux_sym_2416)
    rw [← y2, ← aux_sym_3657 α a, aux_sym_2778, mulVec_zero, mulVec_zero, mulVec_zero]
  obtain ⟨N, n0, n1, aux_sym_6544⟩ := aux_sym_4045 _ _ t fun b w _ => aux_sym_9236 b w
  refine ⟨N, n0, n1.trans (by simpa using hr d), fun a w => ?_⟩
  obtain ⟨y, aux_sym_2778⟩ := aux_lem_3240.1 (aux_le_lem_7911 (aux_lem_18702 h (L.aux_lem_32166 z)) w)
  obtain ⟨a', -, y2⟩ := aux_sym_5336 aux_sym_2778
  obtain ⟨rfl, rfl⟩ : a' = aux_sym_7755 a ∧ φ *ᵥ a' = y := (aux_iff_lem_1301 _ _ _ _).1 y2
  obtain ⟨f, h_step_28263⟩ := aux_sym_6544 (α.1 *ᵥ a) (aux_sym_5088 β *ᵥ φ *ᵥ aux_sym_7755 a) ⟨_, aux_sym_2778, (aux_sym_5555 _ _).trans (congrArg (aux_sym_5035 e · _) (aux_sym_122.aux_eq_lem_11509 _ a).symm)⟩
    fun b w => by simp [aux_sym_9236 b w, aux_decl_12]
  exact ⟨β⁻¹.1 *ᵥ f, by rw [aux_sym_122.aux_eq_lem_11509, ← h_step_28263, mulVec_smul]; exact congrArg _ (aux_sym_3657 β _).symm⟩

theorem aux_sym_7086 (aux_sym_7769 : auxDef_4049) (g : Γ ≤ D.aux_sym_5807 1) (c : AuxNs985 D.L D.y₀ Γ) : ∃ u : aux_sym_3583 D.n ℝ → Fin c.r → ℂ, AuxNs6671 D Γ c.k u ∧
    ∀ s d y, c.AuxNs6552 s d y ↔ y ∈ D.X ∧ AuxNs823 (Subfield.closure (s : Set ℂ)) d (u y) := by
  obtain ⟨B, d1, d2, d3⟩ := aux_sym_7769 D
  refine ⟨fun y i => c.f i (B y), ⟨fun i => let ⟨a, b, t⟩ := (d3 Γ g _).1 _ (c.form i); ⟨aux_mem_lem_2278 v.nu a t, b⟩,
    fun y m z => (c.ne y _ (d1 y m)).elim fun i w => w (congrFun z i), fun x m y m' ⟨s, _, e⟩ =>
      (c.sep x _ y _ (d1 x m) (d1 y m') fun i j => ?_).imp fun _ t => ⟨t.1, x, rfl, t.2⟩⟩, fun s d y => and_congr_right fun m =>
    exists_congr fun K => and_congr_right fun _ => and_congr_right fun _ => ⟨fun t i j => t _ (d1 y m) j i, fun t F f i j => ?_⟩⟩
  · rw [show c.f j (B y) = s * c.f j (B x) from congrFun e j, show c.f i (B y) = s * c.f i (B x) from congrFun e i]
    ring
  · obtain ⟨r, aux_sym_6612, e⟩ := d2 y F f
    rw [e Γ _ _ (c.form i), e Γ _ _ (c.form j), mul_div_mul_left _ _ (pow_ne_zero _ aux_sym_6612)]
    exact t j i
theorem aux_sym_10093 (aux_sym_10648 : AuxNs6120) (aux_sym_7769 : auxDef_4049) (cr : auxDef_13933) (S : aux_sym_10109) (ar : AuxNs326 D.L D.y₀ Γ) : auxDef_2724 D.L D.y₀ Γ := by
  have h := aux_sym_5190 v ar
  refine ⟨?_, fun c => ?_⟩
  · obtain ⟨r, k, u, c, b⟩ := cr D Γ ar
    obtain ⟨B, -, d2, d3⟩ := aux_sym_7769 D
    choose f f1 f2 using fun i => (d3 Γ h.g1 k).2 _ (c.aux_sym_5355 i).1.1 (c.aux_sym_5355 i).2 (b i)
    have q : ∀ y F, AuxNs564 D.L D.y₀ y F → aux_sym_5591 (u y) fun i => f i F := fun y F t => let ⟨s, s0, e⟩ := d2 y F t
      ⟨_, pow_ne_zero k s0, funext fun i => (e Γ k _ (f1 i)).trans (congrArg _ (f2 i y t.1))⟩
    have n : ∀ y F, AuxNs564 D.L D.y₀ y F → (fun i => f i F) ≠ 0 := fun y F t => let ⟨_, s0, e⟩ := q y F t
      e ▸ smul_ne_zero s0 (c.ne y t.1)
    exact ⟨⟨r, k, f, f1, fun y F t => Function.ne_iff.1 (n y F t), fun x F y G t t' m => (c.sep x t.1 y t'.1 (aux_lem_29024 (q x F t)
      (aux_lem_29024 (aux_lem_3815 (n x F t) (n y G t') m) (aux_lem_7253 (q y G t'))))).imp fun _ ⟨a, _, i, j⟩ => ⟨a, i ▸ j⟩⟩⟩
  · obtain ⟨u, a, b⟩ := aux_sym_7086 v aux_sym_7769 h.g1 c
    obtain ⟨s, t⟩ := aux_lem_6553 v aux_sym_10648 ar a S
    unfold dim aux_decl_20 auxDef_14139
    rw [h.e]
    exact ⟨s, fun T i d J j => have m := AuxNs383.aux_sym_5238.aux_subset_lem_65 ((h.snd v).1 T i).1 j
      (t J m (Nat.le_zero.1 ((h.aux_lem_26632 v i j).trans_eq d))).imp fun d w => (b s d J).2 ⟨m, w⟩⟩
omit v in
theorem aux_lem_31377 {y} (m : y ∈ D.X) : IsLeast {U | AuxNs1608 D.L U y} (D.aux_decl_364 y) := ⟨(L.aux_lem_32166 m).2, fun _ a => aux_le_lem_7911 ⟨m, a⟩⟩

theorem all (fb : auxDef_11671) (sc : complexDef_115) (aux_sym_3836 : auxDef_10081) (aux_sym_10648 : AuxNs6120) (aux_sym_7769 : auxDef_4049) (aux_sym_4045 : auxDef_6583) (ms : auxDef_2683) (cr : auxDef_13933) (dg : auxDef_13858) (c2 : subgroupComplexIInterDef)
    (aux_sym_10091 : complexIInterDef) (zp : auxDef_11364) (aux_sym_822 : ∃ S, aux_sym_7375 S) : auxDef_902 := fun n L J Γ m ar => by
  obtain ⟨S, aux_sym_822⟩ := aux_sym_822
  have h := aux_sym_5190 v (D := ⟨n, L, J, m⟩) ar
  refine ⟨(aux_lem_8055 v zp h).1, (aux_lem_8055 v zp h).2, aux_lem_25422 v zp h, aux_sym_250 v zp fb sc aux_sym_3836 aux_sym_10648 aux_sym_7769 dg c2 aux_sym_10091 S h.ar, aux_sym_10093 v aux_sym_10648 aux_sym_7769 cr S h.ar,
    fun c s => ?_, fun c s => ?_⟩ <;> obtain ⟨u, a, b⟩ := aux_sym_7086 v aux_sym_7769 h.g1 c
  · obtain ⟨e, t⟩ := aux_sym_7594 v aux_sym_10648 h.ar a ms aux_sym_822 s
    refine ⟨2 * e, fun d y w => ?_⟩
    obtain ⟨i, j⟩ := (b s d y).1 w
    have q := aux_lem_8405 (a.ne y i) j
    obtain ⟨γ, g, o⟩ := t d y i q
    have z := aux_sym_9938 v.lv (h.g1 g) i
    obtain ⟨⟨l1, aux_sym_1247⟩, aux_sym_2187⟩ := h.aux_sym_218 v z
    refine ⟨γ, g, _, aux_lem_31377 z, aux_sym_5562.mono o (le_of_complex_lem_95 q e), (congrFun (congrFun (aux_eq_lem_1285 (D := ⟨n, L, J, m⟩)) _) _).symm ▸
      ⟨⟨l1, (congrArg (· ∈ _) (aux_sym_3653 γ y)).mp (h.aux_decl_130 ((h.snd v).1 _ l1).1 (inv_mem g) aux_sym_1247)⟩, fun T w =>
        aux_sym_2187 ⟨w.1, h.aux_decl_130 ((h.snd v).1 T w.1).1 g w.2⟩⟩⟩
  · obtain ⟨e, t⟩ := aux_sym_369 v aux_sym_10648 ms aux_sym_4045 aux_sym_822 h.ar a s
    refine ⟨2 * e, fun d y U φ l p w w' => ?_⟩
    obtain ⟨i, j⟩ := (b s d y).1 w
    obtain ⟨i', j'⟩ := (b s d _).1 w'
    obtain rfl := l.unique (aux_lem_31377 i)
    exact (t d y i φ p i' (aux_lem_8405 (a.ne y i) j) (aux_lem_8405 (a.ne _ i') j')).imp fun N o =>
      ⟨o.1, o.2.1.trans (le_of_complex_lem_95 (aux_lem_8405 (a.ne y i) j) e), o.2.2⟩

end aux_sym_6671.AuxNs165
