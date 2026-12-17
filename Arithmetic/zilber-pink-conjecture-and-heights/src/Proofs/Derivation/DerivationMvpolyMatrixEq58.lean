import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix71
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly134
import Proofs.MvPolynomial.MvpolyPolyMatrixEq77

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_7103.P
open Matrix Complex MvPolynomial aux_sym_2281.B aux_sym_6671.aux_sym_10665 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_2902.Ab aux_sym_6671.H aux_sym_6671.N.AuxNs2693 aux_sym_9078.aux_sym_3096
open aux_sym_6671.aux_sym_2902 (aux_decl_357 SL complexDef_375 auxDef_628)
open aux_sym_6671.aux_sym_2902.MvpolyMatrixNs39 (aux_sym_911)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_298.MatrixDetNs28 (aux_sym_7739 det_eq_of_matrix_lem_27)
open aux_sym_9078.F (aux_sym_4014 aux_sym_138)
open aux_sym_4729.AuxNs4961 (aux_sym_151 up aux_sym_7269 aux_sym_2745 aux_eq_lem_6854 aux_le_lem_8047 aux_sym_7446)
open aux_sym_4729.aux_sym_7103 (aux_decl_275 aux_sym_1524 aux_decl_220 aux_decl_43 aux_sym_7403 AuxNs283 aux_decl_340 aux_decl_338 aux_sym_2072 aux_sym_1383 aux_sym_9700 aux_sym_3214 aux_sym_1315)
variable {D : AuxStruct54} {C : D.AuxNs171} {c : AuxStruct68 D} {k : ℕ} {α : aux_sym_5046 D.n ℚ} {y : aux_sym_3583 D.n ℝ} {ζ z : ℂ} {A : Type} [CommRing A] [Algebra ℂ A]
  {R : aux_sym_6662 A c.N} {τ : aux_sym_10006 D →ₐ[ℂ] A} {e e' : A} {B : Matrix (Fin D.n) (Fin c.N) ℂ} {G : Matrix (Fin c.N) (Fin D.n) ℂ} {ν : ℂ}
  (X : aux_sym_2678 c y R τ e B G ν)
  (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (cn : auxDef_10560) (lv : aux_sym_6671.F.aux_sym_3085) (aux_sym_10256 : aux_sym_6671.F.aux_sym_3740) (aux_sym_1033 : aux_sym_6671.F.auxDef_6035) (aux_sym_9575 : aux_sym_6671.F.AuxNs4347)
  (wo : aux_sym_298.complexDef_385) (wz : auxDef_628) (aux_sym_8253 : complexDef_375) (sl : SL) (pc : aux_sym_2902.aux_sym_5976) (hk : aux_sym_2902.aux_sym_7685) (w : AuxStruct23.aux_sym_7418 D 3 (C.θ 3) k) (g : aux_sym_5668 C c k ζ z) (h : D.aux_sym_3590 y)
  {i₀ : Fin (C.r 3)} {I : Fin (c.N + 1) → Fin (C.r 3)} (h0 : aux_sym_5344 C i₀ y ≠ 0) (hI : aux_decl_357 c (aux_decl_176 C 3 ∘ I) y ≠ 0)
  (he : e' = (R.ev e ^ k * aux_sym_5344 C i₀ y)⁻¹ • e ^ k)
include X a2 hc ce cn lv aux_sym_10256 aux_sym_1033 aux_sym_9575 wo wz aux_sym_8253 sl pc hk w g h h0 hI he
theorem mvpoly_complex_eq_lem_9 (a : D.AuxNs199 D α) {M k' : ℕ} (p : 0 < M) (d : 3 ∣ M) (f₁ : ∀ i, D.AuxStruct153 M k (aux_sym_273 α k (aux_sym_5344 C i))) (w' : AuxStruct23.aux_sym_7418 D M (C.θ M) k')
    {t₀ : Fin (C.r M)} (n0 : aux_decl_176 C M t₀ y ≠ 0) : ∃ (Γ : Fin (C.r M) × (Fin (C.r 3) ⊕ Fin (C.r 3)) → A) (P : MvPolynomial _ ℂ)
    (Q : _ → Fin (c.N + 1) → MvPolynomial _ ℂ), (P.IsHomogeneous ((c.N + 1) * (k' + k) + 1) ∧
      ∀ t r, (Q t r).IsHomogeneous ((c.N + 1) * (k' + k) + 1)) ∧
    (∀ q, R.ev (Γ q) = aux_sym_138 (C.θ M) t₀ y q.1 * (aux_sym_260 C k α q.2 y / aux_sym_5344 C i₀ y)) ∧
    (∃ ω, ∀ q (f : aux_sym_10006 D), f.1 = aux_sym_4184 C k M α q → Γ q = τ f * ω) ∧ R.ev (aeval Γ P) = 1 ∧
    (∀ j (f : aux_sym_10006 D), f.1 = aux_sym_260 C k α j → Γ (t₀, j) = e' * τ f) ∧
    ∀ t, aeval Γ P * Γ t = ∑ r, aeval Γ (Q t r) * Γ (t₀, .inl (I r)) ∧
      ∀ a, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (t₀, .inl (I r))) := by
  haveI := X.dom
  have aux_sym_3389 := (C.base M p d).1
  have aux_sym_10434 : ∀ j, D.AuxStruct153 M k (aux_sym_260 C k α j) := Sum.rec (fun i => of_complex_lem_968 lv d (of_complex_lem_817 w i)) f₁
  have aux_sym_7538 := fun J => aux_lem_5968 c wo (F := aux_sym_4184 C k M α ∘ J) fun _ => aux_lem_6664 (of_complex_lem_817 w' _) (aux_sym_10434 _)
  have aux_sym_5737 := (aux_eq_lem_11151 c (α := α) hc ce cn w w' t₀ I h.1).trans_ne (mul_ne_zero (pow_ne_zero _ n0) hI)
  have al := fun x m => aux_lem_29451 c (x := x) a2 hc ce cn lv aux_sym_1033 aux_sym_9575 wo wz aux_sym_8253 sl pc hk w p d w' g m a t₀ I
  have ar := fun x m => aux_lem_7978 (C := C) (x := x) a2 aux_sym_1033 aux_sym_9575 pc hk p d m a t₀
  let m : _ → aux_sym_10006 D := fun t => ⟨aux_decl_176 C M t, aux_sym_3389.aux_sym_5811 t⟩
  let η : _ → aux_sym_10006 D := fun j => ⟨aux_sym_260 C k α j, (aux_sym_10434 j).1⟩
  let H : _ × _ → A := fun q => e ^ (k' + k) * τ (m q.1 * η q.2)
  have hD : ∀ J, (R.aux_sym_9735 (H ∘ J)).det = ν • (e ^ ((c.N + 1) * (k' + k) + 1) * τ ⟨_, (aux_sym_7538 J).1⟩) := fun J =>
    (X.wr (k' + k) (fun i => m (J i).1 * η (J i).2) _ rfl).symm
  generalize hb : (fun r => (t₀, Sum.inl (I r))) = b at aux_sym_5737 al
  generalize (c.N + 1) * (k' + k) + 1 = j at aux_sym_7538 hD ⊢
  choose Q aux_sym_1323 aux_sym_1492 using fun J => (w'.2 j fun x => aux_decl_357 c (aux_sym_4184 C k M α ∘ J) x * aux_decl_357 c (aux_sym_4184 C k M α ∘ b) x ^ (k' - 1)).1
    (by rw [aux_sym_8598 w'.1]; exact aux_lem_6664 (aux_sym_7538 J) (aux_lem_8273 (aux_sym_7538 b) _))
  have hs : ∀ x, aux_decl_176 C M t₀ x ≠ 0 → ∀ Q : MvPolynomial _ ℂ, Q.IsHomogeneous j →
      eval (C.θ M x) Q = aux_decl_176 C M t₀ x ^ j * eval (aux_sym_138 (C.θ M) t₀ x) Q := fun x n Q q =>
    (congrArg (eval · Q) (funext fun j => (mul_div_cancel₀ _ n).symm)).trans (aux_sym_4804.aux_lem_5346 q _ _)
  obtain ⟨l, Λ, l1, aux_sym_1247, aux_sym_2187⟩ := proj (Fin (C.r M)) (right_ne_zero_of_mul ((hs y n0 _ (aux_sym_1323 b)).symm.trans_ne
    ((aux_sym_1492 b y h.1).symm.trans_ne (mul_ne_zero aux_sym_5737 (pow_ne_zero _ aux_sym_5737)))))
  have aux_sym_4257 := fun J => (aux_sym_2187 _).1 _ (aux_sym_1323 J)
  have aux_sym_10539 : ∀ Q x, (aeval m Q).1 x = eval (C.θ M x) Q := fun Q x => aeval_eq_of_mvpoly_lem_45 ((Pi.evalAlgHom ℂ _ x).comp (aux_sym_10006 D).val) m Q
  have rel : ∀ J, τ (aeval m (map aux_sym_4014.subtype (Λ (Q b))) * ⟨_, (aux_sym_7538 J).1⟩ - aeval m (map aux_sym_4014.subtype (Λ (Q J))) * ⟨_, (aux_sym_7538 b).1⟩) = 0 :=
    fun J => (X.ev _).2.2 (den c aux_sym_10256 aux_sym_1033 (Subtype.prop _) (mul_mem (m t₀).2 (aux_sym_7538 b).1) h.1 (mul_ne_zero n0 aux_sym_5737) fun x o n => by
      obtain ⟨n1, aux_sym_6544⟩ : aux_decl_176 C M t₀ x ≠ 0 ∧ aux_decl_357 c (aux_sym_4184 C k M α ∘ b) x ≠ 0 := mul_ne_zero_iff.1 n
      have e : eval (aux_sym_138 (C.θ M) t₀ x) (Q J) = eval (aux_sym_138 (C.θ M) t₀ x) (Q b) *
          (aux_decl_357 c (aux_sym_4184 C k M α ∘ J) x / aux_decl_357 c (aux_sym_4184 C k M α ∘ b) x) := mul_left_cancel₀ (pow_ne_zero j n1) (by
        rw [← mul_assoc, ← hs x n1 _ (aux_sym_1323 J), ← hs x n1 _ (aux_sym_1323 b), ← aux_sym_1492 J x o.1, ← aux_sym_1492 b x o.1]
        field_simp)
      change (aeval m _).1 x * aux_decl_357 c (aux_sym_4184 C k M α ∘ J) x - (aeval m _).1 x * aux_decl_357 c (aux_sym_4184 C k M α ∘ b) x = 0
      rw [aux_sym_10539, aux_sym_10539, hs x n1 _ (aux_sym_4257 b), hs x n1 _ (aux_sym_4257 J), (aux_sym_2187 _).2 _ (ar x o), (aux_sym_2187 _).2 _ (ar x o), e, aux_sym_1247 _ _ (al x o J)]
      field_simp
      ring)
  have e0 := X.ne.1
  obtain ⟨h_step_36316, hω⟩ := (X.loc (e ^ k' * τ (m t₀)) (by
    rw [map_mul, map_pow, (X.ev _).1]; exact mul_ne_zero (pow_ne_zero _ e0) n0)).exists_left_inv
  obtain ⟨ω, h_step_22505⟩ : ∃ ω, ω = (R.ev e ^ k * aux_sym_5344 C i₀ y)⁻¹ • h_step_36316 := ⟨_, rfl⟩
  have h_step_34857 : ∀ q, R.ev (ω * H q) = aux_sym_138 (C.θ M) t₀ y q.1 * (aux_sym_260 C k α q.2 y / aux_sym_5344 C i₀ y) := fun q => by
    have := congrArg R.ev hω
    rw [map_mul, map_one] at this
    simp only [h_step_22505, H, map_mul, map_pow, map_smul, eq_inv_of_mul_eq_one_left this, (X.ev _).1, smul_eq_mul]
    change _ * (_ * aux_decl_176 C M t₀ y)⁻¹ * (_ * (aux_decl_176 C M q.1 y * aux_sym_260 C k α q.2 y)) = aux_decl_176 C M q.1 y / aux_decl_176 C M t₀ y * _
    field_simp
    ring
  let Q' := fun J => rename (fun t => (t, Sum.inl (β := Fin (C.r 3)) i₀)) (map aux_sym_4014.subtype (Λ (Q J)))
  have aux_sym_7835 : ∀ J, aeval (fun q => ω * H q) (Q' J) =
      τ (aeval m (map aux_sym_4014.subtype (Λ (Q J)))) * (ω * e ^ (k' + k) * τ (η (.inl i₀))) ^ j := fun J => by
    rw [aeval_rename, aeval_eq_of_mvpoly_lem_45, ← aux_sym_10665.AuxNs317.aeval_eq_of_mvpoly_lem_2 _ _ (aux_sym_4257 J)]
    exact congrArg (aeval · _) (funext fun t => by simp only [Function.comp, H, map_mul]; ring)
  have aux_sym_1531 : (R.aux_sym_9735 (H ∘ b)).det ≠ 0 := fun q => by
    have := congrArg R.ev q
    rw [hD, map_smul, map_mul, map_pow, (X.ev _).1, map_zero] at this
    exact mul_ne_zero X.ne.2 (mul_ne_zero (pow_ne_zero _ e0) aux_sym_5737) this
  have key : ∀ t (x : A) (y : _ → A), (R.aux_sym_9735 (H ∘ b)).det * x = ∑ r, (R.aux_sym_9735 (Function.update (H ∘ b) r (H t))).det * y r →
      aeval (fun q => ω * H q) (Q' b) * x = ∑ r, aeval (fun q => ω * H q) (Q' (Function.update b r t)) * y r :=
    fun t x y q => mul_left_cancel₀ aux_sym_1531 (by
      rw [mul_left_comm, q, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have := rel (Function.update b r t)
      rw [map_sub, map_mul, map_mul] at this
      rw [← Function.comp_update, hD, hD, aux_sym_7835, aux_sym_7835, Algebra.smul_def, Algebra.smul_def]
      linear_combination (ω * e ^ (k' + k) * τ (η (.inl i₀))) ^ j * algebraMap ℂ A ν * e ^ j * y r * this)
  have ac : ∀ J ν, aux_sym_1701 ((Q' J).coeff ν) := fun J ν => by
    simp only [Q', ← map_rename, coeff_map]; exact iff_of_complex_lem_70.1 (Subtype.prop _)
  refine ⟨fun q => ω * H q, Q' b, fun t r => Q' (Function.update b r t),
    ⟨(aux_sym_4257 _).rename_isHomogeneous, fun _ _ => (aux_sym_4257 _).rename_isHomogeneous⟩, h_step_34857, ⟨ω * e ^ (k' + k), fun q f o => ?_⟩, ?_, fun j f q => ?_, fun t => ?_⟩
  · obtain rfl : f = m q.1 * η q.2 := Subtype.ext o
    exact (mul_assoc _ _ _).symm.trans (mul_comm _ _)
  · rw [aeval_eq_of_mvpoly_lem_45, aeval_rename, ← l1, ← (aux_sym_2187 _).2 _ (ar y h)]
    exact congrArg (eval · _) (funext fun t => (h_step_34857 _).trans ((congrArg _ (div_self h0)).trans (mul_one _)))
  · obtain rfl : f = η j := Subtype.ext q
    simp only [H, he, h_step_22505, map_mul, smul_mul_assoc]
    exact congrArg _ (by linear_combination e ^ k * τ (η j) * hω)
  obtain ⟨c1, c2⟩ := aux_decl_801 R (H ∘ b) (H t)
  subst hb
  refine ⟨key t _ _ ?_, fun a => key t _ _ ?_⟩
  · rw [mul_left_comm, c1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => mul_left_comm _ _ _
  · simp only [Derivation.leibniz, smul_eq_mul]
    rw [mul_add, mul_left_comm, ← mul_assoc _ (H t), c1, c2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by simp only [Function.comp]; ring

variable {t : Fin (C.r 3) → aux_sym_10006 D} (ht : ∀ i, (t i).1 = aux_sym_5344 C i) (a : D.AuxNs199 D α) (b : aux_sym_192 D α y = y) (ch : aux_sym_6671.N.aux_sym_8136) (h_step_5116 : aux_sym_10665.subalgebraComplexDef_3)
  (aux_sym_3558 : F.linIndepComplexCardDef) (pd : aux_sym_4729.aux_sym_7103.mvpolyDetComplexDef_7) {aux_sym_6930 : ℕ} (J₀ : aux_sym_1383 C c k aux_sym_6930 ζ z y α)
include ht a b ch h_step_5116 aux_sym_3558 pd J₀
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem mvpoly_complex_le_lem_4 : ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → A) (u : Fin (C.r 3) ⊕ Fin (C.r 3) → ι) (P : MvPolynomial ι ℂ)
    (Q : ι → Fin (c.N + 1) → MvPolynomial ι ℂ), (Fintype.card ι ≤ aux_sym_4729.A 2 aux_sym_6930 ∧ aux_sym_4729.AuxNs30 (aux_sym_4729.A 70 aux_sym_6930) P ∧ ∀ t r, aux_sym_4729.AuxNs30 (aux_sym_4729.A 70 aux_sym_6930) (Q t r)) ∧
    (∀ t, aux_sym_4729.aux_sym_1701 (aux_sym_4729.A 9 aux_sym_6930) (R.ev (Γ t))) ∧ R.ev (aeval Γ P) = 1 ∧ (∀ j (f : aux_sym_10006 D), f.1 = aux_sym_260 C k α j → Γ (u j) = e' * τ f) ∧
    ∀ t, aeval Γ P * Γ t = ∑ r, aeval Γ (Q t r) * Γ (u (.inl (I r))) ∧
      ∀ a, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (u (.inl (I r)))) := by
  classical
  haveI := X.dom
  obtain ⟨M, k', p, d, w', sz, f₁, aux_sym_7769, ⟨n0, s, s0, aux_sym_8367⟩, h_step_13676, aux_sym_10818⟩ := J₀.aux_sym_10818
  obtain ⟨sd, cm, sα, n1⟩ := J₀.sd
  have aux_sym_8675 := sd.1
  obtain ⟨aux_sym_7014, aux_sym_619, aux_sym_2634, aux_sym_6603, h_step_14060⟩ : k ≤ aux_sym_6930 ∧ k' ≤ aux_sym_6930 ∧ C.r 3 ≤ aux_sym_6930 ∧ C.r M ≤ aux_sym_6930 ∧ c.N ≤ aux_sym_6930 := by omega
  obtain ⟨t₀, n0⟩ : ∃ t, aux_decl_176 C M t y ≠ 0 := Function.ne_iff.1 n0
  obtain ⟨Γ, P, Q, p0, p1, ⟨ω, p2⟩, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := mvpoly_complex_eq_lem_9 X a2 hc ce cn lv aux_sym_10256 aux_sym_1033 aux_sym_9575 wo wz aux_sym_8253 sl pc hk w g h h0 hI he a p d f₁ w' n0
  obtain ⟨l, l1, aux_sym_1247⟩ : ∃ l, aux_sym_4729.aux_sym_1701 (aux_sym_4729.A 4 aux_sym_6930) l ∧ ∀ i, aux_sym_273 α k (aux_sym_5344 C i) y = l * aux_sym_5344 C i y := by
    obtain ⟨ψ, s1, s2⟩ := X.sub α a b
    refine ⟨(G * aux_decl_38 α * B).det ^ k, AuxNs283 aux_sym_8675 ?_ (aux_sym_151 aux_sym_7014), fun i => mul_left_cancel₀ (pow_ne_zero k X.ne.1) ?_⟩
    · rw [show G * aux_decl_38 α * B = 1 + G * ((aux_decl_38 α - 1) * B) by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, X.gb.1, Matrix.mul_assoc, add_sub_cancel], det_one_add_mul_comm,
        Matrix.mul_assoc, X.gb.2]
      exact aux_sym_4729.aux_sym_7103.det_lem_53 sd cm.2 sα
    have := congrArg R.ev (s2 k (t i) ⟨_, (f₁ i).1⟩ (by rw [ht]))
    rw [map_smul, (s1 _).1, map_mul, map_mul, map_pow, (X.ev _).1, (X.ev _).1, ht, smul_eq_mul] at this
    exact this.trans (mul_left_comm _ _ _)
  obtain ⟨t₁, P₀, t1, h1⟩ : ∃ (t₁ : ℂ) (P₀ : _ → MvPolynomial (Fin (C.r M)) ℂ), t₁ ≠ 0 ∧ ∀ j, (P₀ j).IsHomogeneous k ∧
      aux_sym_4729.AuxNs30 (aux_sym_4729.A 9 aux_sym_6930) (P₀ j) ∧ ∀ x ∈ D.X, aux_sym_5344 C i₀ x ^ (k' - 1) * aux_sym_260 C k α j x = t₁ * eval (C.θ M x) (P₀ j) := by
    obtain ⟨⟨t₁, P₁, t1, h1⟩, t₂, P₂, t2, h2⟩ := aux_sym_10818 i₀
    have aux_sym_1323 : ∀ j, aux_sym_4729.AuxNs30 (aux_sym_4729.A 0 aux_sym_6930) (P₁ j) := fun j => ⟨(h1 j).1.totalDegree_le.trans aux_sym_7014, (h1 j).2.1⟩
    have aux_sym_1492 : ∀ j, aux_sym_4729.AuxNs30 (aux_sym_4729.A 0 aux_sym_6930) (P₂ j) := fun j => ⟨(h2 j).1.totalDegree_le.trans aux_sym_7014, (h2 j).2.1⟩
    have aux_sym_3979 : Fintype.card (Fin (C.r M)) ≤ aux_sym_4729.A 0 aux_sym_6930 := (Fintype.card_fin _).trans_le aux_sym_6603
    have e1 := (h1 i₀).2.2 y h.1
    have e2 := (h2 i₀).2.2 y h.1
    have aux_sym_7858 : eval (C.θ M y) (P₂ i₀) ≠ 0 := right_ne_zero_of_mul (e2.symm.trans_ne (mul_ne_zero (pow_ne_zero _ h0)
      (div_ne_zero (b.symm ▸ h0) (pow_ne_zero _ (aux_sym_6258 cn a h.1)))))
    have : aux_sym_4729.aux_sym_1701 (aux_sym_4729.A 6 aux_sym_6930) (t₂ / t₁) := by
      convert aux_sym_7403 aux_sym_8675 (aux_decl_43 aux_sym_8675 l1 (aux_sym_1524 (aux_decl_338 aux_sym_8675 aux_sym_3979 (v := s • C.θ M y) (aux_sym_1323 i₀) aux_sym_8367))) (aux_sym_1524 (aux_decl_338 aux_sym_8675 aux_sym_3979 (v := s • C.θ M y) (aux_sym_1492 i₀) aux_sym_8367)) using 1
      simp only [aux_sym_1247] at e1 e2
      rw [aux_sym_4804.aux_lem_5346 (h1 i₀).1, aux_sym_4804.aux_lem_5346 (h2 i₀).1, div_eq_div_iff t1 (mul_ne_zero (pow_ne_zero _ s0) aux_sym_7858)]
      linear_combination s ^ k * l * e1 - s ^ k * e2
    refine ⟨t₁, Sum.elim P₁ fun j => MvPolynomial.C (t₂ / t₁) * P₂ j, t1, Sum.rec (fun j => ⟨(h1 j).1, aux_decl_220 (aux_sym_1323 j), (h1 j).2.2⟩)
      fun j => ⟨(h2 j).1.C_mul _, aux_decl_220 (aux_sym_4729.aux_sym_7103.aux_decl_444 aux_sym_8675 this (aux_decl_220 (aux_sym_1492 j))), fun x m => ((h2 j).2.2 x m).trans ?_⟩⟩
    rw [Sum.elim_inr, map_mul, eval_C, ← mul_assoc, mul_div_cancel₀ _ t1]
  have v0 : ∀ q, aux_sym_4729.aux_sym_1701 (aux_sym_4729.A 9 aux_sym_6930) (R.ev (Γ q)) := fun q => by
    rw [p1]
    refine aux_decl_43 aux_sym_8675 (aux_sym_1524 (aux_decl_340 aux_sym_8675 (x := C.θ M y) ⟨Function.ne_iff.2 ⟨t₀, n0⟩, s, s0, aux_sym_8367⟩ q.1 t₀)) ?_
    obtain ⟨_, i | i⟩ := q
    · exact aux_sym_1524 (aux_decl_340 aux_sym_8675 h_step_13676 i i₀)
    · change aux_sym_4729.aux_sym_1701 _ (aux_sym_273 α k (aux_sym_5344 C i) y / _)
      rw [aux_sym_1247, mul_div_assoc]
      exact aux_sym_1524 (aux_decl_43 aux_sym_8675 l1 (aux_sym_1524 (aux_decl_340 aux_sym_8675 h_step_13676 i i₀)))
  have aux_sym_10434 : ∀ q, D.AuxStruct153 M (k' + k) (aux_sym_4184 C k M α q) := fun q => aux_lem_6664 (of_complex_lem_817 w' _)
    (Sum.rec (motive := fun j => D.AuxStruct153 M k (aux_sym_260 C k α j)) (fun i => of_complex_lem_968 lv d (of_complex_lem_817 w i)) f₁ q.2)
  let φ : _ → aux_sym_10006 D := fun q => ⟨_, (aux_sym_10434 q).1⟩
  have aux_sym_10539 : ∀ {κ : Type} (u : κ → _) (f : MvPolynomial κ ℂ) x, (aeval (fun o => φ (u o)) f).1 x = eval (fun o => aux_sym_4184 C k M α (u o) x) f :=
    fun u f x => aeval_eq_of_mvpoly_lem_45 ((Pi.evalAlgHom ℂ _ x).comp (aux_sym_10006 D).val) _ f
  have aux_sym_3848 : ω ≠ 0 := fun o => by
    have := p1 (t₀, .inl i₀)
    rw [p2 _ (φ _) rfl, o, mul_zero, map_zero] at this
    exact mul_ne_zero (div_ne_zero n0 n0) (div_ne_zero h0 h0) this.symm
  have aux_sym_5578 : ∀ {κ : Type} (u : κ → _) e (f : MvPolynomial κ ℂ), f.IsHomogeneous e →
      (aeval (fun o => Γ (u o)) f = 0 ↔ ∀ x ∈ D.X, eval (fun o => aux_sym_4184 C k M α (u o) x) f = 0) := fun u e f o => by
    rw [funext fun q => p2 (u q) (φ _) rfl, aux_sym_10665.AuxNs317.aeval_eq_of_mvpoly_lem_2 _ _ o, ← aeval_eq_of_mvpoly_lem_45, mul_eq_zero, or_iff_left (pow_ne_zero _ aux_sym_3848), (X.ev _).2]
    simp only [aux_sym_10539]
  have h_step_16895 : Fintype.card (Fin (C.r M) × (Fin (C.r 3) ⊕ Fin (C.r 3))) ≤ aux_sym_4729.A 2 aux_sym_6930 := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    exact by repeat' first | exact aux_sym_151 ‹_› | exact up ‹_› | exact aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675
  have key := pd A _ R X.dom _ Γ (fun r => (t₀, .inl (I r))) (fun p => ∃ x, aux_sym_4729.aux_sym_7103.aux_sym_8608 D (C.θ M) x ∧ ∃ s : ℂ, ∀ q,
    p q = s * (x q.1 * eval x (P₀ q.2))) (aux_sym_4729.A 30 aux_sym_6930) _ P Q (aux_sym_7269 aux_sym_8675) (Nat.lt_of_add_one_le (by repeat' first | exact aux_sym_151 ‹_› | exact up ‹_› | exact aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)) (by
      have B := aux_sym_7269 aux_sym_8675 (j := 9)
      have : aux_sym_4729.K.aux_sym_2733 (aux_sym_4729.K.aux_sym_4813 B) (C.r M) 0 := ⟨aux_sym_151 aux_sym_6603⟩
      have : aux_sym_4729.K.aux_sym_2733 (aux_sym_4729.K.aux_sym_4813 B) (C.r 3) 0 := ⟨aux_sym_151 aux_sym_2634⟩
      have : aux_sym_4729.K.aux_sym_2733 (aux_sym_4729.K.aux_sym_4813 B) aux_sym_6930 0 := ⟨aux_sym_151 le_rfl⟩
      have := (aux_sym_4729.K.aux_sym_7622.aux_decl_157 (s := aux_sym_4729.K.aux_sym_4813 B) aux_sym_7769).comp
      have := fun j => aux_sym_4729.K.aux_sym_360.aux_sym_1783 (s := aux_sym_4729.K.aux_sym_4813 B) (h1 j).2.1
      exact aux_sym_4729.K.P.aux_lem_13039 (aux_sym_4729.K.aux_lem_3209 B) (aux_eq_lem_6854.trans_le (aux_le_lem_8047 (by decide))))
    (fun _ ⟨x, m, s, e⟩ s' _ => ⟨x, m, s' * s, fun q => by rw [Pi.smul_apply, e, smul_eq_mul, mul_assoc s']⟩)
    (fun e f o => (aux_sym_5578 id e f o).trans ⟨?g1, fun H => ?g2⟩) ?aux_sym_8244 (fun q => ?aux_sym_10718) (fun q => aux_sym_1524 (v0 q)) p0 ⟨aux_sym_838, aux_sym_7726⟩
  case g1 =>
    rintro H p ⟨_, ⟨x, m, s', -, rfl⟩, s, e⟩
    rw [show p = (s * s' * s' ^ k * aux_sym_5344 C i₀ x ^ (k' - 1) / t₁) • fun o => aux_sym_4184 C k M α (id o) x from funext fun q => by
      rw [e, aux_sym_4804.aux_lem_5346 (h1 _).1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff t1]
      change _ = _ * (C.θ M x q.1 * aux_sym_260 C k α q.2 x)
      linear_combination -(s * s' * s' ^ k * C.θ M x q.1) * (h1 q.2).2.2 x m, aux_sym_4804.aux_lem_5346 o, H x m, mul_zero]
  case g2 =>
    refine fun x m => (aux_sym_10539 id f x).symm.trans ((aux_sym_4779 aux_sym_10256 _ (aux_lem_8273 (aux_lem_8273 (of_complex_lem_817 w i₀) (k' - 1)) e).1 _ (aeval (fun o => φ (id o)) f).2
      fun x m => ?_).resolve_left (fun q => pow_ne_zero _ (pow_ne_zero _ h0) (q y h.1)) x m)
    rw [aux_sym_10539, ← aux_sym_4804.aux_lem_5346 o]
    refine H _ ⟨_, ⟨x, m, 1, one_ne_zero, (one_smul _ _).symm⟩, t₁, fun q => ?_⟩
    change aux_sym_5344 C i₀ x ^ (k' - 1) * (C.θ M x q.1 * aux_sym_260 C k α q.2 x) = _
    linear_combination C.θ M x q.1 * (h1 q.2).2.2 x m
  case aux_sym_8244 =>
    rw [show (Γ ∘ fun r => (t₀, .inl (I r))) = (fun i => e' * τ (t i)) ∘ I from funext fun r => aux_sym_2364 _ _ (ht _)]
    exact fun q => det_ne_zero_lem_44 X wo w h0 hI he ht (by rw [← det_eq_lem_75, q, map_zero])
  case aux_sym_10718 =>
    obtain ⟨f, aux_sym_1305, v⟩ := aux_sym_2902.MvpolyMatrixNs39.rel h_step_5116 aux_sym_3558 p d (aux_sym_10665.AuxNs317.aux_eq_lem_6733 ch aux_sym_10256 c)
      (G := fun o => aux_sym_4184 C k M α (o.elim q fun r => (t₀, .inl (I r)))) fun o => aux_sym_10434 _
    obtain ⟨n, f', q0, o, u⟩ := E.top aux_sym_1305
    exact ⟨n, f', q0, o, (aux_sym_5578 _ n f' o).2 fun x m => u _ (v x m)⟩
  obtain ⟨P', Q', r1, r2, aux_sym_1252⟩ := key
  rw [aux_eq_lem_6854] at r1
  exact ⟨_, _, Γ, fun j => (t₀, j), P', Q', ⟨h_step_16895, r1⟩, v0, r2, aux_sym_2364, aux_sym_1252⟩
end aux_sym_6671.aux_sym_7103.P
