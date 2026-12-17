import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleEq12
import Proofs.IntermediateField.IntermediateFieldMatrixDetEq6

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.LT.A
open Matrix aux_sym_6671.L aux_sym_6671.Lie Complex
open aux_sym_6671.aux_sym_5183 (aux_sym_3135 aux_sym_9930 matrixDef_318 aux_sym_92 aux_decl_188 aux_sym_5955 AuxStruct23 aux_sym_1951 aux_sym_10453 aux_decl_474 AuxNs34 aux_sym_10369 aux_sym_7833 auxDef_6731)
open aux_sym_6671.W (aux_sym_816 aux_sym_1372 auxDef_2239)
open aux_sym_6671.aux_sym_10278 (aux_sym_9701)

section
variable {n r : ℕ} {L : MatrixSumStruct n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}
theorem aux_sym_6495 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) {V : Submodule ℂ (aux_sym_3583 n ℂ)} (h : ∀ σ, ∀ v ∈ V, S σ v ∈ V) : ∃ U : aux_sym_5898 n, aux_sym_13 U = V := by
  classical
  have lt : ∀ {u v : aux_sym_3583 n ℂ} {k}, (∀ i, v i = 0 → u i = 0) → v k ≠ 0 → u k = 0 →
      (Finset.univ.filter fun i => u i ≠ 0).card < (Finset.univ.filter fun i => v i ≠ 0).card := fun {u v k} a b c =>
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i d => by simpa using mt (a i) (by simpa using d)).2
      ⟨k, by simpa using b, by simpa using c⟩)
  have ex : ∀ v ∈ V, ∀ k, v k ≠ 0 → ∃ w j, aux_decl_38 w ∈ V ∧ aux_decl_38 w j = 1 ∧ ∀ i, v i = 0 → aux_decl_38 w i = 0 := fun v => by
    induction hn : (Finset.univ.filter fun i => v i ≠ 0).card using Nat.strong_induction_on generalizing v with | _ s ih =>
    subst hn
    intro m k d
    have z : ∀ i, v i = 0 → ((v k)⁻¹ • v) i = 0 := fun i a => by simp [a]
    have o : ((v k)⁻¹ • v) k = 1 := inv_mul_cancel₀ d
    have m' := V.smul_mem (v k)⁻¹ m
    generalize (v k)⁻¹ • v = u at *
    by_cases! c : ∀ ρ i, (S ρ u - u) i = 0
    · choose q hq using fun i => eq_of_complex_lem_251 a2 (c := u i) fun ρ => sub_eq_zero.1 (c ρ i)
      obtain rfl : aux_decl_38 q = u := funext hq
      exact ⟨q, k, m', o, z⟩
    · obtain ⟨ρ, j, c⟩ := c
      have z' : ∀ i, v i = 0 → (S ρ u - u) i = 0 := fun i a => show ρ (u i) - u i = 0 by simp [z i a]
      obtain ⟨w, j, a, b, e⟩ := ih _ (lt z' d (show ρ (u k) - u k = 0 by simp [o])) _ rfl (sub_mem (h ρ u m') m') j c
      exact ⟨w, j, a, b, fun i f => e i (z' i f)⟩
  refine ⟨(V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _), le_antisymm (Submodule.span_le.2 (by
    rintro _ ⟨x, a, rfl⟩; exact a)) fun v => ?_⟩
  induction hn : (Finset.univ.filter fun i => v i ≠ 0).card using Nat.strong_induction_on generalizing v with | _ s ih =>
  subst hn
  intro m
  by_cases! c : ∀ k, v k = 0
  · rw [show v = 0 from funext c]; exact zero_mem _
  obtain ⟨k, c⟩ := c
  obtain ⟨w, j, a, b, e⟩ := ex v m k c
  rw [← sub_add_cancel v (v j • aux_decl_38 w)]
  exact add_mem (ih _ (lt (k := j) (fun i f => by simp [f, e i f]) (fun f => one_ne_zero (b.symm.trans (e j f))) (by simp [b])) _ rfl
    (sub_mem m (V.smul_mem _ a))) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, a, rfl⟩))
theorem AuxNs2322.aux_decl_711 {e f : Fin r → aux_sym_3583 n ℂ} {c : Fin r → ℂ} (t : AuxNs2322 L E A e f c) (cm : aux_sym_3590 E) (aux_sym_1814 : aux_sym_7490 A ∧ 0 < r) (F : aux_decl_960 L E e f)
    {J : aux_sym_3583 n ℝ} {μ : aux_sym_5908 → Fin r → ℤ} (h : ∀ σ i, B L (aux_sym_135 J) (S σ (e i)) = (I * μ σ i) • S σ (e i)) {U : aux_sym_5898 n}
    (s : Lie.Sub L (aux_sym_13 U)) (m : ∀ σ i, S σ (e i) ∈ aux_sym_13 U) (g : ∀ W, (∀ σ, ∀ x ∈ aux_sym_5737 L e f, S σ x ∈ W) → aux_sym_13 U ≤ W) :
    ∃ P : AuxNs2409 L J E A U, P.aux_sym_142 ∧ P.μ = μ := by
  refine ⟨⟨e, f, c, μ, aux_sym_1814, fun i => ⟨t.e0 i, fun k => ⟨t.aux_sym_5495 i k, t.aux_sym_2417 i k⟩, t.aux_sym_3644 i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.aux_sym_2110 i j⟩, h, fun σ i j => ?_, ⟨⟨s, m⟩,
    fun W w => g W fun σ x a => aux_mem_lem_1558 w.1 (fun i => ⟨w.2 σ i, by
      rw [t.AuxNs367]; exact W.smul_mem _ (w.2 _ i)⟩) a⟩, fun W aux_sym_3055 aux_sym_2416 σ i j => (F σ).elim
    (fun p => aux_le_lem_4531 aux_sym_3055 aux_sym_2416 (aux_mem_lem_252 (t.mem_of_complex_lem_135 cm p (aux_mem_lem_1976 i)) (aux_mem_lem_1976 j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : aux_sym_360 E σ (.refl ℂ)
  · rcases aux_sym_360.aux_sym_105 cm p.symm with k | k
    · rw [((t.aux_sym_5495 i).aux_sym_1028 (t.aux_sym_2417 i)).congr k]; exact t.aux_sym_260 i j
    · rw [((t.aux_sym_5495 i).aux_sym_1028 (t.aux_sym_2417 i)).conj k, show S aux_sym_4629 (S (.refl ℂ) (B L (e i) (f i))) = _ from t.aux_sym_76 i, map_neg, LinearMap.neg_apply,
        t.aux_sym_260, neg_zero]
  · exact t.aux_sym_1126 F p (aux_mem_lem_252 (aux_mem_lem_1976 i) (aux_mem_lem_1644 i)) (aux_mem_lem_252 (aux_mem_lem_1976 j) (aux_mem_lem_1644 j))
end

variable {D : AuxStruct54} {J : aux_sym_3583 D.n ℝ} {E : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : aux_sym_5908 → ι → ℤ}
  {𝔪 h_step_6904 : Submodule ℂ (aux_sym_9930 ι)} {ρ : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_9930 ι} {U : Finset ι} {t : aux_sym_5046 D.n ℚ} (R : aux_sym_3135 D J E h ν 𝔪 ρ) (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3)
  (l : AuxNs34 E h ν 𝔪 h_step_6904 U)
include R a2 l
theorem matrix_iff_lem_21 : ∃ (V : aux_sym_5898 D.n) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : AuxNs2409 D.L J E A V), P.aux_sym_142 ∧ Aᵀ = A ∧ 2 ≤ r ∧
    (∃ σ, P.μ σ ≠ 0) ∧ (∀ v, v ∈ aux_sym_13 V ↔ ∀ σ, ρ (S σ v) ∈ h_step_6904) ∧ ∀ x ∈ aux_sym_10258 E ρ, ρ x ∈ h_step_6904 → x ∈ aux_sym_13 V := by
  have cm := R.mem.2.1
  obtain ⟨r, A, e, c, μ, g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654, aux_sym_4651, ⟨aux_sym_421, aux_sym_9160⟩, aux_sym_712⟩ := l.gen
  choose x x1 aux_sym_9368 using fun i => aux_eq_lem_16310 R (l.aux_sym_10448.2.1 (aux_sym_9160 i).1)
  choose y aux_sym_2778 y2 using fun i => aux_eq_lem_16310 R (l.aux_sym_10448.2.1 (aux_sym_9160 i).2)
  have t : AuxNs2322 D.L E A x y c := ⟨fun i => (aux_sym_4651 i).1, fun i z => (aux_sym_4651 i).2.1 (by rw [← aux_sym_9368, z, map_zero]),
    fun i => aux_lem_11485 R a2 (x1 i) (by rw [aux_sym_9368]; exact (aux_sym_4651 i).2.2.1), fun i => aux_lem_11485 R a2 (aux_sym_2778 i) (by rw [y2]; exact fun p q => (aux_sym_4651 i).2.2.1 q p),
    fun i => aux_eq_lem_1414 R (mem_of_complex_lem_77 complex_lem_226 (x1 i)) (Submodule.smul_mem _ _ (aux_sym_2778 i)) (aux_eq_lem_3602 R (by
      rw [map_smul, aux_sym_9368, y2, mul_smul_comm]; exact (aux_sym_4651 i).2.2.2.1)),
    fun i j => aux_eq_lem_1414 R (mem_of_complex_lem_112 R _ (x1 i)) (Submodule.smul_mem _ _ (x1 i)) (by
      rw [eq_of_complex_lem_1024 R, eq_of_complex_lem_1024 R, map_smul, aux_sym_9368, aux_sym_9368, y2, Int.cast_smul_eq_zsmul]; exact ((aux_sym_4651 i).2.2.2.2.2 j).2),
    fun i j d => aux_eq_lem_1414 R (mem_of_complex_lem_112 R _ (aux_sym_2778 j)) (zero_mem _) (by rw [eq_of_complex_lem_1024 R, aux_sym_9368, y2, (((aux_sym_4651 i).2.2.2.2.2 j).1 d).2, sub_self, map_zero])⟩
  have F : ∀ σ, ¬ aux_sym_360 E σ (.refl ℂ) → ∀ u ∈ aux_sym_10258 E ρ, ∀ v ∈ aux_sym_10258 E ρ, B D.L (S σ u) v = 0 := fun σ p u a v b =>
    aux_eq_lem_1414 R (mem_of_complex_lem_112 R _ b) (zero_mem _) (by rw [eq_of_complex_lem_1024 R, (complex_iff_lem_20.1 a σ).resolve_left p]; simp)
  have aux_sym_6682 : Lie.Sub D.L (h_step_6904.comap ρ) := fun u a v b => Submodule.mem_comap.2 (by rw [aux_sym_1028, R.lie]; exact aux_sym_421 _ a _ b)
  have aux_sym_3055 : aux_sym_5737 D.L x y ≤ aux_sym_10258 E ρ := aux_le_lem_4531 (fun u _ v b => mem_of_complex_lem_112 R u b) fun i => ⟨x1 i, aux_sym_2778 i⟩
  have aux_sym_2416 : aux_sym_5737 D.L x y ≤ h_step_6904.comap ρ := aux_le_lem_4531 aux_sym_6682 fun i => ⟨Submodule.mem_comap.2 (by rw [aux_sym_9368]; exact (aux_sym_9160 i).1),
    Submodule.mem_comap.2 (by rw [y2]; exact (aux_sym_9160 i).2)⟩
  have aux_sym_9490 : ∀ u ∈ aux_sym_10258 E ρ, ρ u ∈ h_step_6904 → u ∈ aux_sym_5737 D.L x y := fun u a b => by
    obtain ⟨v, c, d⟩ := aux_sym_712 (a := (aux_sym_5737 D.L x y).map ρ) ⟨by
      rintro _ ⟨u, a, rfl⟩ _ ⟨v, b, rfl⟩
      exact ⟨_, aux_mem_lem_252 a b, eq_of_complex_lem_1024 R u v⟩, fun i => ⟨⟨_, aux_mem_lem_1976 i, aux_sym_9368 i⟩, _, aux_mem_lem_1644 i, y2 i⟩⟩ b
    rwa [← aux_eq_lem_1414 R (aux_sym_3055 c) a d]
  have mv : ∀ v, v ∈ ⨅ σ : aux_sym_5908, (h_step_6904.comap ρ).comap (S σ) ↔ ∀ σ, ρ (S σ v) ∈ h_step_6904 := fun v => by
    simp only [Submodule.mem_iInf, Submodule.mem_comap]
  obtain ⟨V, hV⟩ := aux_sym_6495 a2 fun τ v a => (mv _).2 fun σ => (mv v).1 a (τ.trans σ)
  rw [← hV] at mv
  have aux_sym_4648 : ∀ u ∈ aux_sym_5737 D.L x y, u ∈ aux_sym_13 V := fun u a => (mv u).2 fun σ => (complex_iff_lem_20.1 (aux_sym_3055 a) σ).elim (fun p => aux_sym_2416 (t.mem_of_complex_lem_135 cm p a))
    fun z => by rw [z]; exact zero_mem _
  obtain ⟨P, p1, rfl⟩ := t.aux_decl_711 cm ⟨⟨t.two, fun i j d => (((aux_sym_4651 i).2.2.2.2.2 j).1 d).1, ⟨1, fun _ => one_pos, by
      rwa [show diagonal 1 = (1 : Matrix (Fin r) (Fin r) ℤ) from rfl, mul_one]⟩, aux_sym_10718⟩, by omega⟩
    (fun σ => (em _).imp_right fun p i j => ⟨F σ p _ (x1 i) _ (x1 j), F σ p _ (x1 i) _ (aux_sym_2778 j)⟩) (J := J) (μ := μ) (fun σ i => by
      rw [← aux_eq_lem_4214 σ (aux_sym_135 J), ← aux_eq_lem_8101, aux_eq_lem_1414 R (mem_of_complex_lem_112 R (S σ.symm (aux_sym_135 J)) (x1 i)) (Submodule.smul_mem _ (σ.symm (I * μ σ i)) (x1 i)) ((R.aux_sym_4448 σ _).trans (by
        rw [map_smul, aux_sym_9368, (aux_sym_4651 i).2.2.2.2.1, map_mul, map_intCast, mul_smul, Int.cast_smul_eq_zsmul])), eq_of_complex_lem_864, σ.apply_symm_apply])
    (U := V) (fun u a v b => (mv _).2 fun σ => comap_lem_10 aux_sym_6682 σ u ((mv u).1 a σ) v ((mv v).1 b σ)) (fun σ i => aux_mem_lem_754 σ _ (aux_sym_4648 _ (aux_mem_lem_1976 i)))
    fun W a v b => by
      obtain ⟨T, hT⟩ := complex_finset_eq_lem_2 R
      choose u u1 aux_sym_8753 using fun σ : aux_sym_5908 => aux_eq_lem_16310 R (R.ran (S σ.symm v))
      rw [aux_eq_lem_12306 R (x := v) (y := ∑ σ ∈ T, S σ (u σ)) fun τ => ?_]
      · exact sum_mem fun σ _ => a σ _ (aux_sym_9490 _ (u1 σ) (by rw [aux_sym_8753]; exact (mv v).1 b _))
      obtain ⟨σ, -, p, e⟩ := hT τ
      have := eq_zero_of_complex_lem_21 R p (x := S σ.symm v - u σ) (by rw [map_sub, aux_sym_8753, sub_self])
      rwa [map_sub, map_sub, sub_eq_zero, ← e u u1, ← aux_eq_lem_10052 τ σ, aux_eq_lem_4214] at this
  exact ⟨V, r, A, P, p1, g2, g1, aux_sym_1654, mv, fun u a b => aux_sym_4648 u (aux_sym_9490 u a b)⟩
omit a2 in
theorem aux_eq_lem_6595 (a : aux_sym_7833 ρ (aux_sym_5955 U) t) (i : D.AuxNs199 D t) (j : aux_sym_816 t J = J) {V : aux_sym_5898 D.n} (mv : ∀ v, v ∈ aux_sym_13 V ↔ ∀ σ, ρ (S σ v) ∈ h_step_6904)
    (s : Lie.Sub D.L (aux_sym_13 V)) (aux_sym_9867 : ∀ v ∈ aux_sym_13 V, B D.L (aux_sym_135 J) v ∈ aux_sym_13 V) : {x ∈ aux_sym_94 D.L J | x - J ∈ aux_sym_4713 V} = W.aux_sym_4831 D (aux_sym_1372 t) := by
  have aux_sym_5952 := aux_sym_10142 R.mem.1
  have hb : aux_sym_10576 D.L (aux_sym_1372 t) := Top.U.aux_sym_10518.aux_decl_221 ℝ i.2.2.1
  replace j : aux_sym_1372 t *ᵥ J = J := j
  rw [W.aux_sym_4831, ← aux_eq_lem_12938 R.mem.1]
  refine Set.ext fun x => and_congr_right fun b => ⟨fun c => ?_, fun c => ?_⟩
  · rw [← sub_left_inj (a := J)]
    refine ((congrArg _ j.symm).trans (mulVec_sub _ _ _).symm).trans (aux_injective_lem_170 ((aux_eq_lem_7715 t _).trans (aux_eq_lem_12306 R fun σ => ?_)))
    rw [eq_of_complex_lem_255, ← mul_one (ρ _), ← l.aux_sym_8154.inv.1, ← mul_assoc, a, aux_iff_lem_1863.2 (l.aux_sym_10448.2.2 _ ((mv _).1 (aux_lem_1289.2 c) σ)), mul_assoc, l.aux_sym_8154.inv.1,
      mul_one]
  obtain ⟨v, d, rfl⟩ := (aux_lem_2630 aux_sym_5952).1.le b
  have e : aux_sym_1372 t *ᵥ v = v := (iff_of_submodule_lem_19 aux_sym_5952 d (U := LinearMap.eqLocus (aux_sym_1372 t).mulVecLin .id) (fun u (f : aux_sym_1372 t *ᵥ u = u) w
    (g : aux_sym_1372 t *ᵥ w = w) => (hb.aux_sym_1028 u w).trans (by rw [f, g]; rfl)) fun w (g : aux_sym_1372 t *ᵥ w = w) => (hb.aux_sym_1028 J w).trans
    (by rw [j, g]; rfl)).1 (show aux_sym_1372 t *ᵥ (aux_sym_4184 D.L J v - J) = aux_sym_4184 D.L J v - J by rw [mulVec_sub, c, j])
  refine (iff_of_submodule_lem_19 aux_sym_5952 d (fun u f w g => aux_lem_1289.1 (by rw [aux_sym_1028, aux_eq_lem_7569]; exact s _ (aux_lem_1289.2 f) _ (aux_lem_1289.2 g))) fun w g =>
    aux_lem_1289.1 (by rw [aux_eq_lem_7569]; exact aux_sym_9867 _ (aux_lem_1289.2 g))).2 (aux_lem_1289.1 ((mv _).2 fun σ =>
      l.aux_sym_5807 σ.symm _ (R.ran _) (aux_lem_20755 R d.1 σ.symm) (aux_iff_lem_1863.1 ?_)))
  rw [← a, ← eq_of_complex_lem_255, ← aux_eq_lem_7715, show aux_sym_816 t v = v from e]
omit R l
theorem aux_sym_60 : auxDef_6731 := fun D J E ι _ _ h ν 𝔪 ρ R h_step_6904 U t l a i j aux_sym_8675 => by
  have aux_sym_5952 := aux_sym_10142 R.mem.1
  obtain ⟨V, r, A, P, p1, p2, aux_sym_838, ⟨σ₀, aux_sym_2364⟩, mv, aux_sym_4565⟩ := matrix_iff_lem_21 R a2 l
  obtain ⟨m, L', φ, J', h', ⟨-, z, -, im, ⟨q, q0, hq⟩, P', e1, e2⟩, inj, hm, hj, aux_sym_5923⟩ := matrix_iff_lem aux_sym_5952 P
  obtain ⟨α, aux_sym_5336, aux_sym_5555⟩ : ∃ α : Matrix (Fin D.n) (Fin m) ℚ, aux_sym_10798 φ = aux_sym_9701 α ∧ aux_sym_833 φ = aux_sym_4062 α := ⟨φ.map Int.cast,
    Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, Matrix.ext fun _ _ => (Rat.cast_intCast _).symm⟩
  rw [aux_sym_5336] at inj hm hj aux_sym_5923
  rw [aux_sym_5555] at z im hq
  have aux_sym_4182 : J' ∈ aux_sym_94 L' J' := mem_connectedComponentIn h'
  have R' : aux_sym_3135 ⟨m, L', J', h'⟩ J' E h ν h_step_6904 (ρ ∘ₗ (aux_sym_9701 α).mulVecLin) := ⟨⟨aux_sym_4182, R.mem.2.1, l.aux_sym_10448.1, R.mem.2.2.2⟩,
    fun x y => (congrArg ρ (hm x y)).trans (eq_of_complex_lem_1024 R _ _), fun k => aux_lem_13452 R (x := aux_sym_9701 α *ᵥ Pi.single k 1) (by
      rw [← aux_eq_lem_8533, ← aux_eq_lem_8500]; exact aux_lem_20939 _), fun x => by have := aux_lem_25425 R (aux_sym_9701 α *ᵥ x); rwa [eq_of_complex_lem_255] at this,
    fun x b => inj ((R.inj _ fun σ => (congrArg ρ (eq_of_complex_lem_255 α σ x)).trans (b σ)).trans (mulVec_zero _).symm),
    fun x => (mv _).1 ((aux_sym_5923 _).2 ⟨x, rfl⟩) (.refl ℂ), fun X b => by
      obtain ⟨x, c, rfl⟩ := aux_eq_lem_16310 R (l.aux_sym_10448.2.1 b)
      obtain ⟨x, rfl⟩ := (aux_sym_5923 x).1 (aux_sym_4565 x c b)
      exact ⟨x, rfl, fun σ => (complex_iff_lem_20.1 c σ).imp_right (congrArg ρ (eq_of_complex_lem_255 α σ x)).symm.trans⟩, fun σ x => by
      have := of_complex_lem_863 R σ (aux_sym_9701 α *ᵥ S σ x)
      rwa [← hj, eq_of_complex_lem_255, eq_of_complex_lem_255, aux_eq_lem_8101, aux_eq_lem_4070] at this⟩
  have aux_sym_8248 : ∀ (ω : aux_sym_5046 D.n ℚ) (ω' : aux_sym_5046 m ℚ) (f : ℂ), (∀ x, ρ (aux_sym_9701 ω *ᵥ x) = f • ρ x) →
      (∀ x, ρ (aux_sym_9701 α *ᵥ aux_sym_9701 ω' *ᵥ x) = f • ρ (aux_sym_9701 α *ᵥ x)) → ω * α = α * ω' := fun ω ω' f b c =>
    ext_iff_mulVec.2 fun v => aux_lem_29068 (aux_eq_lem_12306 R fun σ => by simp only [← mulVec_mulVec, aux_eq_lem_8500, eq_of_complex_lem_255, b, c])
  have qs : ∀ {k} (q : ℚ) (x : aux_sym_3583 k ℂ), aux_sym_9701 (q • 1 : aux_sym_5046 k ℚ) *ᵥ x = (q : ℂ) • x := fun q => eq_of_linear_map_complex_lem_8 (f := mulVecLin _)
    (g := (q : ℂ) • .id) fun v => (aux_eq_lem_8500 _ v).symm.trans (by rw [smul_mulVec, one_mulVec]; exact funext fun _ => Rat.cast_mul _ _)
  refine ⟨⟨m, L', J', h'⟩, α, J - aux_sym_816 α J', J', ⟨⟨⟨fun (b : J' = 0) => aux_sym_2364 (funext fun k => ?_), (Top.U.aux_lem_20427 P' h').2⟩,
    (LinearMap.finrank_range_of_inj (f := α.mulVecLin) fun x y e => aux_lem_29068 (inj ((aux_eq_lem_8500 α x).symm.trans
      ((congrArg aux_decl_38 e).trans (aux_eq_lem_8500 α y))))).trans (Module.finrank_fin_fun ℚ), fun x => ⟨ext_iff_mulVec.2 fun y => aux_lem_29068 (by
        simp only [← mulVec_mulVec, aux_eq_lem_12169, aux_eq_lem_8500 α, hm]), by rw [← eq_of_matrix_lem_481, mulVec_mulVec]; erw [z]; exact zero_mulVec _⟩⟩,
    (Set.image_congr fun y _ => ?_).trans (im.trans (aux_eq_lem_6595 R l a i j mv P.gen.1.1 fun v b => ?_)), ⟨fun ω b => ?_, fun ω b => ?_⟩,
    q, q0, Matrix.ext fun u v => Rat.cast_injective (α := ℝ) ?_⟩, add_sub_cancel _ _, ?_,
    ⟨J', aux_sym_4182, E, r, A, P', R.mem.2.1, e2 p1, p2, aux_sym_838⟩, R'⟩
  · refine aux_eq_lem_5759 (x := S σ₀ (P'.e k)) ?_ (aux_ne_zero_lem_852 ((aux_sym_9805 P').e0 k))
    rw [← e1, ← aux_sym_4448, show aux_sym_135 J' = 0 from congrArg aux_sym_135 b]; simp
  · rw [mulVec_sub, add_sub, add_sub, add_comm]; rfl
  · obtain ⟨x, rfl⟩ := (aux_sym_5923 v).1 b
    exact (aux_sym_5923 _).2 ⟨_, hj x⟩
  · obtain ⟨f, c, d, e⟩ := aux_eq_lem_13633 R b
    exact (aux_lem_9395 R' a2 c d).imp fun ω' g => ⟨g.1, aux_sym_8248 ω ω' f e g.2⟩
  · obtain ⟨f, c, d, e⟩ := aux_eq_lem_13633 R' b
    exact (aux_lem_9395 R a2 c d).imp fun ω' g => ⟨g.1, aux_sym_8248 ω' ω f g.2 e⟩
  · simpa [mul_apply, aux_sym_9261, aux_sym_4062, Rat.smul_def] using congrFun (congrFun hq u) v
  · obtain ⟨ω, b, nb⟩ := aux_sym_8675
    obtain ⟨f, c, d, e⟩ := aux_eq_lem_13633 R b
    obtain ⟨v, aux_sym_6589⟩ := aux_sym_3787 R'
    refine (aux_lem_9395 R' a2 c d).imp fun ω' g => ⟨g.1, fun q u => nb q (ext_iff_mulVec.2 fun w => aux_lem_29068 (aux_eq_lem_12306 R fun σ => ?_))⟩
    have := g.2 (aux_decl_38 v)
    rw [u, qs, map_smul] at this
    rw [aux_eq_lem_8500, aux_eq_lem_8500, eq_of_complex_lem_255, eq_of_complex_lem_255, e, qs, map_smul, smul_left_injective ℂ aux_sym_6589 this]

end aux_sym_6671.LT.A
