import Proofs.Derivation.DerivationMvpolyMatrix93
import Proofs.IntermediateField.IntermediateFieldFinrankRingHom6
import Proofs.Matrix.MatrixDetTrace45

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7103.P
open Matrix Complex MvPolynomial aux_sym_2281.B aux_sym_6671.aux_sym_10665 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_2902.Ab aux_sym_6671.H aux_sym_6671.N.AuxNs2693 aux_sym_9078.aux_sym_3096
open aux_sym_6671.aux_sym_2902 (aux_decl_357 SL complexDef_375 auxDef_628)
open aux_sym_6671.aux_sym_2902.MvpolyMatrixNs39 (aux_sym_911)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_298.MatrixDetNs28 (aux_sym_7739 det_eq_of_matrix_lem_27)
open aux_sym_9078.F (aux_sym_4014 aux_sym_138)

theorem of_complex_lem_731 {σ : Type} {P : MvPolynomial σ ℂ} {v : σ → ℂ} (h : ∀ ν, aux_sym_1701 (P.coeff ν)) (h' : ∀ i, aux_sym_1701 (v i)) : aux_sym_1701 (aeval v P) := by
  rw [aeval_def, eval₂_eq]
  exact iff_of_complex_lem_70.1 (sum_mem fun ν _ => mul_mem (iff_of_complex_lem_70.2 (h ν)) (prod_mem fun i _ => _root_.pow_mem (iff_of_complex_lem_70.2 (h' i)) _))
theorem det_of_complex_lem {n : ℕ} {J W T : aux_sym_5046 n ℂ} (j : ∀ a b, aux_sym_1701 (J a b)) (w : ∀ a b, aux_sym_1701 (W a b)) (d : W.det ≠ 0) (e : J * W = W * T) :
    aux_sym_1701 W.det ∧ ∀ a b, aux_sym_1701 (T a b) := by
  obtain ⟨J, rfl⟩ : ∃ J₀, aux_sym_4014.subtype.mapMatrix J₀ = J := ⟨of fun a b => ⟨_, iff_of_complex_lem_70.2 (j a b)⟩, rfl⟩
  obtain ⟨W, rfl⟩ : ∃ W₀, aux_sym_4014.subtype.mapMatrix W₀ = W := ⟨of fun a b => ⟨_, iff_of_complex_lem_70.2 (w a b)⟩, rfl⟩
  have := congrArg (adjugate (aux_sym_4014.subtype.mapMatrix W) * ·) e
  simp only [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul] at this
  rw [← RingHom.map_adjugate, ← map_mul, ← map_mul] at this
  rw [← RingHom.map_det] at this d ⊢
  exact ⟨iff_of_complex_lem_70.1 W.det.2, fun a b => iff_of_complex_lem_70.1 ((eq_div_of_mul_eq d ((mul_comm _ _).trans (congrFun₂ this a b).symm)).symm ▸
    div_mem (Subtype.prop _) W.det.2)⟩
theorem aux_sym_1964 : ∃ l : ℂ →+ ℂ, l 1 = 1 ∧ ∀ x, aux_sym_1701 (l x) ∧ ∀ a, aux_sym_1701 a → l (a * x) = a * l x := by
  obtain ⟨l, hl⟩ := (LinearMap.toSpanSingleton aux_sym_4014 ℂ 1).exists_leftInverse_of_injective (LinearMap.ker_toSpanSingleton aux_sym_4014 one_ne_zero)
  exact ⟨aux_sym_4014.subtype.toAddMonoidHom.comp l.toAddMonoidHom, congrArg Subtype.val (by simpa using LinearMap.congr_fun hl 1 : l 1 = 1),
    fun x => ⟨iff_of_complex_lem_70.1 (l x).2, fun a h => congrArg Subtype.val (l.map_smul ⟨a, iff_of_complex_lem_70.2 h⟩ x)⟩⟩
theorem eq_of_complex_lem_445 {N : ℕ} (Λ : Fin N → ℂ) : aux_sym_7739 1 0 (diagonal Λ) = diagonal (Fin.cons 1 Λ) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [aux_sym_7739, diagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

variable {D : AuxStruct54} {C : D.AuxNs171} (c : AuxStruct68 D) {k : ℕ} {α : aux_sym_5046 D.n ℚ} {y : aux_sym_3583 D.n ℝ} {ζ z : ℂ}
theorem aux_sym_472 (hy : y ∈ D.X) : ∃ m : ℕ, 0 < m ∧ ∀ (K : AuxStruct297) q g, 0 < q → aux_sym_8996 D q g → aux_sym_192 D g y = y → ∀ i j, aux_sym_2788 K (q * m) (g i j) := by
  obtain ⟨s, s0, hs⟩ := aux_sym_298.aux_sym_3719.norm_le_lem_68 (aux_sym_122.aux_lem_24295 hy)
  obtain ⟨m, hm⟩ := Finite.exists_le fun j => ⌈Pi.single j 1 ⬝ᵥ D.aux_sym_6532 y *ᵥ Pi.single j 1 / s⌉₊
  refine ⟨m + 1, m.succ_pos, fun K q g p a e i j => ⟨SubfieldClass.ratCast_mem K _, ?_, fun τ => ?_⟩⟩
  · obtain ⟨r, rfl⟩ := a.2 i j
    convert (complex_lem_267 (r * (m + 1))).mul (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (g i j).num)) using 1
    rw [eq_intCast, ← Rat.cast_intCast, ← Rat.mul_den_eq_num]
    push_cast; ring
  have b := (aux_sym_5026 a.1).1
  have h1 := hs (aux_sym_4062 g *ᵥ Pi.single j 1)
  have h2 := aux_eq_lem_12043 b y
  rw [show aux_sym_4062 g *ᵥ y = y from e] at h2
  rw [h2, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, mulVec_mulVec _ _ (aux_sym_4062 g), nonsing_inv_mul _ b.1,
    one_mulVec, ← le_div_iff₀' s0] at h1
  have h3 := norm_le_pi_norm (aux_sym_4062 g *ᵥ Pi.single j 1) i
  have h4 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 p
  rw [show (aux_sym_4062 g *ᵥ Pi.single j 1) i = g i j from congrFun (mulVec_single_one _ j) i] at h3
  rw [map_ratCast, ← ofReal_ratCast, norm_real]
  push_cast
  nlinarith [Nat.ceil_le.1 (hm j), sq_nonneg (‖aux_sym_4062 g *ᵥ Pi.single j 1‖ - 1), norm_nonneg (aux_sym_4062 g *ᵥ Pi.single j 1), m.cast_nonneg (α := ℝ)]

variable {A : Type} [CommRing A] [Algebra ℂ A]
structure aux_sym_2678 (y : aux_sym_3583 D.n ℝ) (R : aux_sym_6662 A c.N) (τ : aux_sym_10006 D →ₐ[ℂ] A) (e : A) (B : Matrix (Fin D.n) (Fin c.N) ℂ)
    (G : Matrix (Fin c.N) (Fin D.n) ℂ) (ν : ℂ) : Prop where
  dom : IsDomain A
  loc : R.Loc
  gb : G * B = 1 ∧ B * G = D.pm y
  ne : R.ev e ≠ 0 ∧ ν ≠ 0
  ev : ∀ f, R.ev (τ f) = f.1 y ∧ (τ f = 0 ↔ ∀ x ∈ D.X, f.1 x = 0)
  wr : ∀ k (f : Fin (c.N + 1) → aux_sym_10006 D) (w : aux_sym_10006 D), w.1 = aux_decl_357 c (fun i => (f i).1) →
    ν • (e ^ ((c.N + 1) * k + 1) * τ w) = (R.aux_sym_9735 fun i => e ^ k * τ (f i)).det
  sub : ∀ g, D.AuxNs199 D g → aux_sym_192 D g y = y → ∃ ψ, R.Sub ψ (G * aux_decl_38 g * B) ∧
    ∀ k (f f' : aux_sym_10006 D), f'.1 = aux_sym_273 g k f.1 → e ^ k * τ f' = (G * aux_decl_38 g * B).det ^ k • ψ (e ^ k * τ f)
variable {c} {R : aux_sym_6662 A c.N} {τ : aux_sym_10006 D →ₐ[ℂ] A} {e e' : A} {B : Matrix (Fin D.n) (Fin c.N) ℂ} {G : Matrix (Fin c.N) (Fin D.n) ℂ} {ν : ℂ}
  (X : aux_sym_2678 c y R τ e B G ν)
include X
theorem aux_sym_2678.aux_sym_10091 {P : aux_sym_5046 c.N ℂ} (p : P.det ≠ 0) : aux_sym_2678 c y (aux_sym_10091 R P) τ e (B * P) (P⁻¹ * G) (P.det * ν) :=
  ⟨X.dom, X.loc, ⟨by rw [Matrix.mul_assoc, ← Matrix.mul_assoc G, X.gb.1, one_mul, nonsing_inv_mul _ p.isUnit],
    by rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ p.isUnit, X.gb.2]⟩, ⟨X.ne.1, mul_ne_zero p X.ne.2⟩, X.ev,
    fun k f w h => by rw [det_eq_of_complex_lem_2, ← X.wr k f w h, mul_smul], fun g a b => by
      obtain ⟨ψ, s, t⟩ := X.sub g a b
      rw [show P⁻¹ * G * aux_decl_38 g * (B * P) = P⁻¹ * (G * aux_decl_38 g * B * P) by simp only [Matrix.mul_assoc], det_mul, det_mul,
        det_nonsing_inv, Ring.inverse_eq_inv, mul_comm _ P.det, inv_mul_cancel_left₀ p]
      exact ⟨ψ, aux_lem_27596 s (mul_nonsing_inv_cancel_left _ _ p.isUnit).symm, t⟩⟩
theorem aux_sym_2678.aux_sym_8248 (a : D.AuxNs199 D α) (b : aux_sym_192 D α y = y) : D.pm y * B = B ∧ aux_decl_38 α * B = B * (G * aux_decl_38 α * B) ∧ G * aux_decl_38 α * B * G = G * aux_decl_38 α := by
  have := aux_eq_lem_10161 (aux_sym_5026 a).1 y
  rw [show aux_sym_4062 α *ᵥ y = y from b, aux_eq_lem_4380] at this
  have e : D.pm y * B = B := by rw [← X.gb.2, Matrix.mul_assoc, X.gb.1, Matrix.mul_one]
  exact ⟨e, by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, X.gb.2, ← this, Matrix.mul_assoc, e], by
    rw [Matrix.mul_assoc, X.gb.2, Matrix.mul_assoc, this, ← Matrix.mul_assoc, ← X.gb.2, ← Matrix.mul_assoc, X.gb.1, Matrix.one_mul]⟩
theorem aux_sym_2678.aux_sym_197 {n : ℂ} (he : e' = n • e ^ k) (f : Fin (c.N + 1) → aux_sym_10006 D) (w : aux_sym_10006 D) (h : w.1 = aux_sym_2902.aux_decl_357 c fun i => (f i).1) :
    (R.aux_sym_9735 fun i => e' * τ (f i)).det = (n ^ (c.N + 1) * ν) • (e ^ ((c.N + 1) * k + 1) * τ w) := by
  simp only [he, smul_mul_assoc]
  rw [eq_of_complex_lem_932, det_smul_of_tower, ← X.wr k f w h, Fintype.card_fin, mul_smul]

variable (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (cn : auxDef_10560) (lv : aux_sym_6671.F.aux_sym_3085) (aux_sym_10256 : aux_sym_6671.F.aux_sym_3740) (aux_sym_1033 : aux_sym_6671.F.auxDef_6035) (aux_sym_9575 : aux_sym_6671.F.AuxNs4347)
  (wo : aux_sym_298.complexDef_385) (wz : auxDef_628) (aux_sym_8253 : complexDef_375) (sl : SL) (pc : aux_sym_2902.aux_sym_5976) (hk : aux_sym_2902.aux_sym_7685) (w : AuxStruct23.aux_sym_7418 D 3 (C.θ 3) k) (g : aux_sym_5668 C c k ζ z) (h : D.aux_sym_3590 y)
  {i₀ : Fin (C.r 3)} {I : Fin (c.N + 1) → Fin (C.r 3)} (h0 : aux_sym_5344 C i₀ y ≠ 0) (hI : aux_decl_357 c (aux_decl_176 C 3 ∘ I) y ≠ 0)
  (he : e' = (R.ev e ^ k * aux_sym_5344 C i₀ y)⁻¹ • e ^ k)
include a2 hc ce cn lv aux_sym_10256 aux_sym_1033 aux_sym_9575 wo wz aux_sym_8253 sl pc hk w g h h0 hI he
theorem mvpoly_complex_eq_lem_12 (a : D.AuxNs199 D α) : ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → A) (u : Fin (C.r 3) ⊕ Fin (C.r 3) → ι) (P : MvPolynomial ι ℂ)
    (Q : ι → Fin (c.N + 1) → MvPolynomial ι ℂ), (∀ ν, aux_sym_1701 (P.coeff ν) ∧ ∀ t r, aux_sym_1701 ((Q t r).coeff ν)) ∧ (∀ t, aux_sym_1701 (R.ev (Γ t))) ∧
    R.ev (aeval Γ P) = 1 ∧ (∀ j (f : aux_sym_10006 D), f.1 = aux_sym_260 C k α j → Γ (u j) = e' * τ f) ∧
    ∀ t, aeval Γ P * Γ t = ∑ r, aeval Γ (Q t r) * Γ (u (.inl (I r))) ∧
      ∀ a, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (u (.inl (I r)))) := by
  haveI := X.dom
  obtain ⟨M, p, d, f₁, -⟩ := aux_lt_lem_659 c lv wo sl w a
  have aux_sym_3389 := (C.base M p d).1
  obtain ⟨k', w'⟩ : ∃ k', AuxStruct23.aux_sym_7418 D M (C.θ M) k' := aux_sym_3389.full
  obtain ⟨t₀, n0⟩ : ∃ t, aux_decl_176 C M t y ≠ 0 := Function.ne_iff.1 (aux_sym_3389.model.ne y h.1)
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
  generalize (c.N + 1) * (k' + k) + 1 = j at aux_sym_7538 hD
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
  refine ⟨_, inferInstance, fun q => ω * H q, fun j => (t₀, j), Q' b, fun t r => Q' (Function.update b r t),
    fun ν => ⟨ac _ _, fun _ _ => ac _ _⟩, fun q => ?_, ?_, fun j f q => ?_, fun t => ?_⟩
  · exact (h_step_34857 q).symm ▸ (ar y h _).mul ((aux_lem_23595 c a2 aux_sym_1033 aux_sym_9575 pc hk g h a i₀).1 _)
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

variable {t : Fin (C.r 3) → aux_sym_10006 D} (ht : ∀ i, (t i).1 = aux_sym_5344 C i) (a : D.AuxNs199 D α) (b : aux_sym_192 D α y = y)
include ht
omit a2 hc ce cn lv aux_sym_10256 aux_sym_1033 aux_sym_9575 wz aux_sym_8253 sl pc hk g h hI h0 in
theorem aux_sym_4404 : (aux_sym R ((fun i => e' * τ (t i)) ∘ I)).det = (R.ev e ^ k * aux_sym_5344 C i₀ y)⁻¹ ^ (c.N + 1) * ν *
    (R.ev e ^ ((c.N + 1) * k + 1) * aux_decl_357 c (aux_decl_176 C 3 ∘ I) y) := by
  rw [← det_eq_lem_75, show (R.aux_sym_9735 ((fun i => e' * τ (t i)) ∘ I)).det = _ from X.aux_sym_197 he (t ∘ I) ⟨_, (aux_lem_5968 c wo (F := aux_decl_176 C 3 ∘ I)
    fun _ => of_complex_lem_817 w _).1⟩ (congrArg (aux_decl_357 c) (funext fun i => (ht (I i)).symm)), map_smul, map_mul, map_pow, (X.ev _).1]
  rfl
omit a2 hc ce cn lv aux_sym_10256 aux_sym_1033 aux_sym_9575 wz aux_sym_8253 sl pc hk g h in
theorem det_ne_zero_lem_44 : (aux_sym R ((fun i => e' * τ (t i)) ∘ I)).det ≠ 0 := (aux_sym_4404 X wo w he ht).trans_ne (mul_ne_zero (mul_ne_zero (pow_ne_zero _
  (inv_ne_zero (mul_ne_zero (pow_ne_zero _ X.ne.1) h0))) X.ne.2) (mul_ne_zero (pow_ne_zero _ X.ne.1) hI))
include a b
theorem aux_lem_17680 : ∃ ψ, R.Sub ψ (G * aux_decl_38 α * B) ∧ ∃ l, l = (G * aux_decl_38 α * B).det ^ k ∧ (∀ i (f : aux_sym_10006 D), f.1 = aux_sym_273 α k (aux_sym_5344 C i) →
    e' * τ f = l • ψ (e' * τ (t i))) ∧ aux_sym_1701 l ∧ l ≠ 0 ∧ ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → A) (u u' : Fin (C.r 3) → ι)
    (P : MvPolynomial ι ℂ) (Q : ι → Fin (c.N + 1) → MvPolynomial ι ℂ), (∀ ν, aux_sym_1701 (P.coeff ν) ∧ ∀ t r, aux_sym_1701 ((Q t r).coeff ν)) ∧
    (∀ t, aux_sym_1701 (R.ev (Γ t))) ∧ R.ev (aeval Γ P) = 1 ∧ (∀ i, Γ (u i) = e' * τ (t i) ∧ Γ (u' i) = l • ψ (e' * τ (t i))) ∧
    (∀ a t, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (u (I r)))) ∧
    ∃ J, (∀ r s, aux_sym_1701 (J r s)) ∧ (of fun r s => R.ev (aeval Γ (Q (u' (I r)) s))) = l • J ∧
      J * aux_sym R ((fun i => e' * τ (t i)) ∘ I) = aux_sym R ((fun i => e' * τ (t i)) ∘ I) * aux_sym_7739 1 0 (G * aux_decl_38 α * B) := by
  obtain ⟨ψ, s1, s2⟩ := X.sub α a b
  obtain ⟨M, -, -, f₁, -⟩ := aux_lt_lem_659 c lv wo sl w a
  obtain ⟨ι, _, Γ, u, P, Q, p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := mvpoly_complex_eq_lem_12 X a2 hc ce cn lv aux_sym_10256 aux_sym_1033 aux_sym_9575 wo wz aux_sym_8253 sl pc hk w g h h0 hI he a
  generalize G * aux_decl_38 α * B = T at s1 s2 ⊢
  have e1 : ∀ i (f : aux_sym_10006 D), f.1 = aux_sym_273 α k (aux_sym_5344 C i) → e' * τ f = T.det ^ k • ψ (e' * τ (t i)) := fun i f q => by
    rw [he, smul_mul_assoc, smul_mul_assoc, s2 k (t i) f (by rw [q, ht]), map_smul, smul_comm]
  have e2 := fun i => aux_sym_2364 (.inl i) _ (ht i)
  have aux_sym_7858 := fun i => aux_sym_2364 (.inr i) ⟨_, (f₁ i).1⟩ rfl
  have aux_sym_755 := fun i => (aux_sym_7858 i).trans (e1 i _ rfl)
  have aux_sym_6595 : R.ev e' * aux_sym_5344 C i₀ y = 1 := by
    rw [he, map_smul, map_pow, smul_eq_mul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ X.ne.1) h0)]
  have aux_sym_8197 : R.ev (Γ (u (.inr i₀))) = T.det ^ k := by rw [aux_sym_755, map_smul, (s1 _).1, map_mul, (X.ev _).1, ht, aux_sym_6595, smul_eq_mul, mul_one]
  have aux_sym_7933 : T.det ^ k ≠ 0 := by
    rw [← aux_sym_8197, aux_sym_7858, map_mul, (X.ev _).1]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one aux_sym_6595) (div_ne_zero (b.symm ▸ h0) (pow_ne_zero _ (aux_sym_6258 cn a h.1)))
  refine ⟨ψ, s1, _, rfl, e1, aux_sym_8197 ▸ p2 _, aux_sym_7933, ι, inferInstance, Γ, u ∘ .inl, u ∘ .inr, P, Q, p1, p2, aux_sym_838, fun i => ⟨e2 i, aux_sym_755 i⟩,
    fun a t => (aux_sym_7726 t).2 a, _, fun r s => ?_, (smul_inv_smul₀ aux_sym_7933 _).symm, ?_⟩
  · exact (aux_sym_8197 ▸ p2 _ : aux_sym_1701 _).inv.mul (by rw [of_apply, aeval_eq_of_mvpoly_lem_45]; exact of_complex_lem_731 (fun ν => (p1 ν).2 _ _) p2)
  rw [smul_mul_assoc, inv_smul_eq_iff₀ aux_sym_7933, ← aux_eq_lem_5126 s1]
  ext r j
  refine Fin.cases ?_ (fun j => ?_) j
  · have := congrArg R.ev (aux_sym_7726 (u (.inr (I r)))).1
    simp only [map_mul R.ev (aeval _ _), aux_sym_838, one_mul, map_sum, e2, aux_sym_755, map_smul] at this
    exact this.symm
  · have := congrArg R.ev ((aux_sym_7726 (u (.inr (I r)))).2 j)
    simp only [map_mul R.ev (aeval _ _), aux_sym_838, one_mul, map_sum, e2, aux_sym_755, Derivation.map_smul, map_smul] at this
    exact this.symm

variable {O : ValuationSubring ℂ} {γ : O.ValueGroup} (h_step_37974 : 1 < γ)
  (hγ : ∀ v μ, v ≠ 0 → D.pm y *ᵥ v = v → aux_decl_38 α *ᵥ v = μ • v → O.valuation μ = γ)
include hγ
omit a2 hc ce cn lv aux_sym_10256 aux_sym_1033 aux_sym_9575 wo wz aux_sym_8253 sl pc hk w g h h0 hI he ht in
theorem eq_of_complex_lem_1063 {ξ : Fin c.N → ℂ} {μ : ℂ} (n : ξ ≠ 0) (q : (G * aux_decl_38 α * B) *ᵥ ξ = μ • ξ) : O.valuation μ = γ :=
  hγ (B *ᵥ ξ) μ (fun z => n (by rw [← one_mulVec ξ, ← X.gb.1, ← mulVec_mulVec, z, mulVec_zero]))
    (by rw [mulVec_mulVec, (X.aux_sym_8248 a b).1]) (by rw [mulVec_mulVec, (X.aux_sym_8248 a b).2.1, ← mulVec_mulVec, q, mulVec_smul])
include h_step_37974
theorem aux_sym_10011 (aux_sym_1143 : auxDef_12607) (sp : ⨆ μ, Module.End.eigenspace (aux_decl_38 α).mulVecLin μ = ⊤) : ∃ (P : aux_sym_5046 c.N ℂ) (Λ : Fin c.N → ℂ), P.det ≠ 0 ∧
    P⁻¹ * G * aux_decl_38 α * (B * P) = diagonal Λ ∧ (∀ a, aux_sym_1701 (Λ a)) ∧ ∀ i j, aux_sym_1701 (aux_sym (aux_sym_10091 R P) ((fun i => e' * τ (t i)) ∘ I) i j) := by
  obtain ⟨ψ, -, l, -, -, -, -, ι, _, Γ, u, u', P, Q, -, p2, -, aux_sym_2364, -, J, aux_sym_7167, -, aux_sym_4350⟩ :=
    aux_lem_17680 X a2 hc ce cn lv aux_sym_10256 aux_sym_1033 aux_sym_9575 wo wz aux_sym_8253 sl pc hk w g h h0 hI he ht a b
  obtain ⟨P, Λ, p, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := aux_sym_1143 _ J _ _ aux_sym_7167 (fun i => by have := p2 (u (I i)); rwa [(aux_sym_2364 _).1] at this) (det_ne_zero_lem_44 X wo w h0 hI he ht) aux_sym_4350
    (eq_top_iff.2 fun ξ _ => by
      rw [← one_mulVec ξ, ← X.gb.1, ← mulVec_mulVec]
      refine (sp.ge.trans (iSup_le fun μ v q => ?_ : _ ≤ Submodule.comap G.mulVecLin
        (⨆ μ, Module.End.eigenspace (G * aux_decl_38 α * B).mulVecLin μ))) (Submodule.mem_top (x := B *ᵥ ξ))
      refine Submodule.mem_iSup_of_mem μ (Module.End.mem_eigenspace_iff.2 ?_)
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, (X.aux_sym_8248 a b).2.2, ← mulVec_mulVec,
        show aux_decl_38 α *ᵥ v = μ • v from Module.End.mem_eigenspace_iff.1 q, mulVec_smul]) fun q => by
      obtain ⟨ξ, n, q⟩ := exists_mulVec_eq_zero_iff.2 q
      rw [sub_mulVec, sub_eq_zero, one_mulVec] at q
      exact h_step_37974.ne ((map_one _).symm.trans (eq_of_complex_lem_1063 X a b hγ n (q.trans (one_smul _ _).symm)))
  exact ⟨P, Λ, p, by rw [← nonsing_inv_mul_cancel_left _ (diagonal Λ) p.isUnit, ← aux_sym_1323]; simp only [Matrix.mul_assoc], aux_sym_1492,
    (aux_lem_30637 R P _).symm ▸ aux_sym_4257⟩
theorem of_complex_lem_891 (li : mvpolyDetComplexDef_5) {Λ : Fin c.N → ℂ} (d : G * aux_decl_38 α * B = diagonal Λ) (aux_sym_1492 : ∀ a, aux_sym_1701 (Λ a))
    (aux_sym_4257 : ∀ i j, aux_sym_1701 (aux_sym R ((fun i => e' * τ (t i)) ∘ I) i j)) :
    ∃ (K : AuxStruct297) (c : ℕ), FiniteDimensional ℚ K ∧ ∀ M, N.aux_sym_1601 K (R.aux_sym_5969 (fun i => e' * τ (t i)) M) (2 ^ (M + 2) ^ c) := by
  obtain ⟨ψ, s, l, -, -, l1, aux_sym_7933, ι, _, Γ, u, u', P, Q, p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726, J, -, aux_sym_7167, aux_sym_4350⟩ :=
    aux_lem_17680 X a2 hc ce cn lv aux_sym_10256 aux_sym_1033 aux_sym_9575 wo wz aux_sym_8253 sl pc hk w g h h0 hI he ht a b
  have v : ∀ i, O.valuation (Λ i) = γ := fun i => eq_of_complex_lem_1063 X a b hγ (ξ := Pi.single i 1) (by simp) (by
    rw [d, diagonal_mulVec_single, ← Pi.single_smul]; rfl)
  rw [d] at s aux_sym_4350
  obtain ⟨K, m, f, H⟩ := li A _ R ι _ Γ (u ∘ I) (u' ∘ I) P Q l Λ p1 l1 (fun i => ⟨aux_sym_1492 i, fun r => by
    rw [Function.comp_apply, (aux_sym_2364 _).1]; exact aux_sym_4257 r i.succ⟩) p2 aux_sym_838 aux_sym_7726 (fun w r => by
      rw [Function.comp_apply, Function.comp_apply, (aux_sym_2364 _).1, (aux_sym_2364 _).2, eq_of_complex_lem_549, finset_list_eq_of_complex_lem_2 s, mul_assoc]) fun w' n => by
    have aux_sym_3482 : O.valuation (w'.map Λ).prod = γ ^ w'.length := by
      clear n
      induction w' with
      | nil => simp
      | cons i w ih => rw [List.map_cons, List.prod_cons, map_mul, ih, v, List.length_cons, pow_succ']
    refine left_ne_zero_of_mul (b := (aux_sym R ((fun i => e' * τ (t i)) ∘ I)).det) ?_
    rw [← det_mul, show (of fun r s => R.ev (aeval Γ (Q ((u' ∘ I) r) s))) = l • J from aux_sym_7167, mul_smul, ← smul_sub, smul_mul_assoc,
      sub_mul, aux_sym_4350, smul_mul_assoc, one_mul, ← mul_one (_ • aux_sym R _), smul_mul_assoc, ← mul_smul_comm, ← mul_sub, eq_of_complex_lem_445,
      smul_one_eq_diagonal, diagonal_sub, det_smul, det_mul, det_diagonal]
    refine mul_ne_zero (pow_ne_zero _ aux_sym_7933) (mul_ne_zero (det_ne_zero_lem_44 X wo w h0 hI he ht) (Finset.prod_ne_zero_iff.2 fun i _ q => ?_))
    have q := aux_sym_3482.symm.trans (congrArg O.valuation (sub_eq_zero.1 q))
    have := pow_lt_pow_right₀ h_step_37974 (show 1 < w'.length from n)
    rw [pow_one, q] at this
    revert this
    exact Fin.cases (fun q => h_step_37974.not_gt (q.trans_eq (map_one _))) (fun i q => q.ne (v i).symm) i
  exact ⟨K, m, f, fun M => (H M).imp fun _ q => ⟨q.1, q.2.1, fun x ⟨i, w, n, e⟩ => q.2.2 x ⟨u i, w, n, (aux_sym_2364 i).1.symm ▸ e⟩⟩⟩

omit X w g h h0 hI he ht a b h_step_37974 hγ in
theorem aux_sym_4731 (ex : matrixDetAlgHomDef) (aux_sym_10648 : complexISupDef) (aux_sym_1143 : auxDef_12607) (li : mvpolyDetComplexDef_5) (sz : auxDef_2568) : aux_sym_3950 := fun D C c k w ζ z y g h => by
  classical
  obtain ⟨A, _, _, R₀, τ, e, B₀, G₀, x1, aux_sym_9368, aux_sym_9616, aux_sym_647, aux_sym_3929, aux_sym_3541, aux_sym_3114, aux_sym_8301⟩ := ex D c y h.1
  have X₀ : aux_sym_2678 c y R₀ τ e B₀ G₀ 1 :=
    ⟨x1, aux_sym_9368, ⟨aux_sym_9616, aux_sym_647⟩, ⟨aux_sym_3929, one_ne_zero⟩, aux_sym_3541, fun k f w q => (one_smul _ _).trans (aux_sym_3114 k f w q), aux_sym_8301⟩
  have aux_sym_3389 := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨i₀, h0⟩ : ∃ i, aux_sym_5344 C i y ≠ 0 := Function.ne_iff.1 (aux_sym_3389.model.ne y h.1)
  obtain ⟨I, hI⟩ : ∃ I, aux_decl_357 c (aux_decl_176 C 3 ∘ I) y ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl aux_sym_3389 c y h.1).2
  obtain ⟨t, ht⟩ : ∃ t : _ → aux_sym_10006 D, ∀ i, (t i).1 = aux_sym_5344 C i := ⟨fun i => ⟨aux_sym_5344 C i, aux_sym_3389.aux_sym_5811 i⟩, fun _ => rfl⟩
  obtain ⟨e', he⟩ : ∃ e', e' = (R₀.ev e ^ k * aux_sym_5344 C i₀ y)⁻¹ • e ^ k := ⟨_, rfl⟩
  obtain ⟨g₀, a₀, b₀, sp, O, γ, h_step_37974, hγ⟩ := aux_sym_10648 D y h
  obtain ⟨P, Λ, p, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := aux_sym_10011 X₀ a2 hc ce cn lv aux_sym_10256 aux_sym_1033 aux_sym_9575 wo wz aux_sym_8253 sl pc hk w g h h0 hI he ht a₀ b₀ h_step_37974 hγ aux_sym_1143 sp
  have X := X₀.aux_sym_10091 p
  replace he : e' = ((aux_sym_10091 R₀ P).ev e ^ k * aux_sym_5344 C i₀ y)⁻¹ • e ^ k := he
  generalize aux_sym_10091 R₀ P = R, B₀ * P = B, P⁻¹ * G₀ = G, P.det * 1 = ν at X he aux_sym_1323 aux_sym_4257
  obtain ⟨K₁, c₁, f₁, H₁⟩ := of_complex_lem_891 X a2 hc ce cn lv aux_sym_10256 aux_sym_1033 aux_sym_9575 wo wz aux_sym_8253 sl pc hk w g h h0 hI he ht a₀ b₀ h_step_37974 hγ li aux_sym_1323 aux_sym_1492 aux_sym_4257
  have aux_sym_5737 := det_ne_zero_lem_44 X wo w h0 hI he ht
  have e0 := X.ne.1
  have h_step_5294 := X.ne.2
  have PD : ∀ α, D.AuxNs199 D α → aux_sym_192 D α y = y → ∃ ψ, R.Sub ψ (G * aux_decl_38 α * B) ∧ (∀ i (f : aux_sym_10006 D), f.1 = aux_sym_273 α k (aux_sym_5344 C i) →
      e' * τ f = (G * aux_decl_38 α * B).det ^ k • ψ (e' * τ (t i))) ∧ ∀ r s, aux_sym_1701 ((G * aux_decl_38 α * B) r s) := fun α a b => by
    obtain ⟨ψ, s, l, rfl, q, -, -, ι, _, Γ, u, u', P, Q, -, -, -, -, -, J, aux_sym_7167, -, aux_sym_4350⟩ :=
      aux_lem_17680 X a2 hc ce cn lv aux_sym_10256 aux_sym_1033 aux_sym_9575 wo wz aux_sym_8253 sl pc hk w g h h0 hI he ht a b
    exact ⟨ψ, s, q, fun r s => (det_of_complex_lem aux_sym_7167 aux_sym_4257 aux_sym_5737 aux_sym_4350).2 r.succ s.succ⟩
  choose ψ s1 s2 aux_sym_7098 using PD
  obtain ⟨n, hn⟩ : ∃ n, n = (R.ev e ^ k * aux_sym_5344 C i₀ y)⁻¹ := ⟨_, rfl⟩
  have n0 : n ≠ 0 := hn ▸ inv_ne_zero (mul_ne_zero (pow_ne_zero _ e0) h0)
  obtain ⟨z', hz⟩ : ∃ z', z' = z * n ^ ((c.N + 1) * k + 1) / (n ^ (c.N + 1) * ν) ^ k := ⟨_, rfl⟩
  have az : aux_sym_1701 z' := by
    have o := (D.aux_sym_5807 3).one_mem
    have := ((aux_lem_23595 c a2 aux_sym_1033 aux_sym_9575 pc hk g h ((lv D 3).2 1 (aux_sym_298.aux_sym_9507.aux_lem_7335 o)) i₀).2 (I, 0, I 0)).mul
      ((det_of_complex_lem aux_sym_4257 aux_sym_4257 aux_sym_5737 rfl).1.pow k).inv
    rw [aux_sym_1749, aux_eq_lem_1532 c (F' := aux_sym_5344 C ∘ I) (fun j x m => by
      rcases eq_or_ne j 0 with rfl | n
      · rw [Function.update_self, aux_eq_lem_767]; exact aux_eq_lem_11283 cn (of_complex_lem_817 w _) o m
      · rw [Function.update_of_ne n]) h.1, ← pow_succ', Nat.sub_add_cancel w.1, aux_sym_4404 X wo w he ht, ← hn] at this
    convert this using 1
    replace hI : aux_decl_357 c (aux_sym_5344 C ∘ I) y ≠ 0 := hI
    change _ = _ * ((_ * (_ * aux_decl_357 c (aux_sym_5344 C ∘ I) y)) ^ k)⁻¹
    have aux_sym_3731 := mul_ne_zero (pow_ne_zero (c.N + 1) n0) h_step_5294
    generalize n ^ (c.N + 1) * ν = μ, (c.N + 1) * k + 1 = j at hz aux_sym_3731 ⊢
    rw [hz, hn, inv_pow]
    simp only [mul_pow, ← pow_mul, mul_comm j k]
    field_simp
  rw [← hn] at he
  obtain ⟨l, l1, aux_sym_1247⟩ := aux_sym_1964
  let E : Option (Fin c.N × Fin c.N × Fin D.n × Fin D.n) → ℂ := fun o => o.elim z' fun q => l (G q.1 q.2.2.1 * B q.2.2.2 q.2.1)
  haveI := IntermediateField.finiteDimensional_adjoin (S := Set.range E) (K := ℚ) (Set.forall_mem_range.2 fun o =>
    IsAlgebraic.isIntegral (Option.rec az (fun _ => (aux_sym_1247 _).1) o))
  let K := K₁ ⊔ IntermediateField.adjoin ℚ (Set.range E)
  obtain ⟨d₀, d1, d2⟩ := lt_of_complex_finset_lem (k := K) (Finset.univ.image E) fun a m => (le_sup_right : _ ≤ K)
    (IntermediateField.subset_adjoin _ _ (by simpa using m))
  replace d2 := fun o => d2 _ (Finset.mem_image_of_mem E (Finset.mem_univ o))
  obtain ⟨m, m0, hm⟩ := aux_sym_472 h.1
  obtain ⟨c₂, H₂⟩ := sz K c.N k
  obtain ⟨c₀, H₀⟩ : aux_sym_5800 fun W => (W + (2 * W ^ c₁ + m * d₀ * (D.n * D.n + 1))) ^ c₂ := by pb
  refine ⟨A, inferInstance, inferInstance, R, τ, e', K, c₀, t, X.dom, X.loc, fun q => ?_, inferInstance, fun f => (X.ev f).2, ht,
    ⟨I, (det_eq_lem_75 R _).trans_ne aux_sym_5737⟩, fun q M p => ?_⟩
  · have := congrArg R.ev (he.symm.trans q)
    rw [map_smul, map_pow, map_zero] at this
    exact mul_ne_zero n0 (pow_ne_zero _ e0) this
  obtain ⟨d₁, p₁, b₁, j₁⟩ := le_of_complex_lem_76 (H₁ (M + 1))
  have pp : 0 < d₁ * (q * (m * d₀ * (D.n * D.n + 1))) := by positivity
  obtain ⟨d, u1, aux_sym_8753, aux_sym_10939⟩ := H₂ A R _ {α // aux_sym_8996 D q α ∧ aux_sym_192 D α y = y} (fun i => e' * τ (t i)) (fun α => ψ α α.2.1.1 α.2.2)
    (fun α => G * aux_decl_38 α.1 * B) z' M (2 * (M + q + 2) ^ c₁ + (q + m * d₀ * (D.n * D.n + 1))) (fun α => s1 _ _ _) (of_complex_lem_472 pp (by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul (b₁.trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))))
        (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)) (by
      rintro x (o | rfl | ⟨α, r, s, rfl⟩)
      · exact aux_sym_2788.up ⟨(le_sup_left : _ ≤ K) (j₁ x o).1, (j₁ x o).2⟩ (dvd_mul_right _ _) pp
      · exact (d2 none).up ⟨d₁ * q * m * (D.n * D.n + 1), by ring⟩ pp
      have := (aux_sym_1247 1).2 _ (aux_sym_7098 _ α.2.1.1 α.2.2 r s)
      rw [l1, mul_one] at this
      rw [← this, show (G * aux_decl_38 α.1 * B) r s = ∑ o : Fin D.n × Fin D.n, α.1 o.2 o.1 * (G r o.2 * B o.1 s) by
        simp only [mul_apply, Fintype.sum_prod_type, Finset.sum_mul, map_apply, mul_comm (G _ _), mul_assoc], map_sum]
      refine (sum_mem_of_complex_finset_lem_18 (D := q * m * d₀) (m := D.n * D.n + 1) (fun o _ => ?_) (by simp)).up ⟨d₁, by ring⟩ pp
      rw [(aux_sym_1247 _).2 _ (isAlgebraic_rat ℚ _)]
      exact (hm K q _ p α.2.1 α.2.2 _ _).mul (d2 (some (r, s, o.2, o.1)))))
  have le : (2 : ℝ) ^ (M + (2 * (M + q + 2) ^ c₁ + (q + m * d₀ * (D.n * D.n + 1))) + 2) ^ c₂ ≤ 2 ^ (M + q + 2) ^ c₀ :=
    pow_le_pow_right₀ one_le_two (le_of_eq_of_le (congrArg (· ^ c₂) (by ring)) (H₀ _ (by omega)))
  refine ⟨d, u1, aux_sym_8753.trans le, fun x o => (aux_sym_10939 x (o.imp_right ?_)).imp_right (And.imp_right fun q τ => (q τ).trans le)⟩
  rintro ⟨⟨f, α, a, aux_sym_9003, aux_sym_6212, aux_sym_2337⟩, w', n', rfl⟩
  refine ⟨(⟨α, aux_sym_9003, aux_sym_6212⟩, a), w', n', congrArg _ ?_⟩
  obtain ⟨M', -, d', f₂, -⟩ := aux_lt_lem_659 c lv wo sl w aux_sym_9003.1
  have f₀ : ∀ i, D.AuxStruct153 M' k ((aux_sym_5344 C ∘ a.1) i) := fun i => of_complex_lem_968 lv d' (of_complex_lem_817 w (a.1 i))
  have tt : Subtype.val ∘ t = aux_sym_5344 C := funext ht
  let w₁ : aux_sym_10006 D := ⟨_, (aux_lem_5968 c wo (aux_sym_2698 _ f₀ (f₂ a.2.2) a.2.1)).1⟩
  let w₂ : aux_sym_10006 D := ⟨_, (aux_lem_5968 c wo f₀).1⟩
  have e1 := X.aux_sym_197 he (Function.update (t ∘ a.1) a.2.1 ⟨_, (f₂ a.2.2).1⟩) w₁ (congrArg (aux_decl_357 c)
    ((Function.comp_update Subtype.val _ _ _).trans (by rw [← Function.comp_assoc, tt])).symm)
  have e2 := X.aux_sym_197 he (t ∘ a.1) w₂ (congrArg (aux_decl_357 c) (congrArg (· ∘ a.1) tt).symm)
  obtain rfl : f = z • (w₁ * w₂ ^ (k - 1)) := Subtype.ext aux_sym_2337
  refine Eq.trans ?_ (congrArg₂ (fun u v => z' • (u * v ^ (k - 1))) ((congrArg (fun F => (R.aux_sym_9735 F).det)
    ((congrArg (Function.update _ _) (s2 α aux_sym_9003.1 aux_sym_6212 a.2.2 ⟨_, (f₂ a.2.2).1⟩ rfl).symm).trans
      (Function.comp_update (fun f => e' * τ f) (t ∘ a.1) _ _).symm)).trans e1) e2).symm
  change e' ^ ((c.N + 1) * k + 1) * τ (z • (w₁ * w₂ ^ (k - 1))) = _
  generalize (c.N + 1) * k + 1 = j at hz ⊢
  rw [he, smul_pow, ← pow_mul, aux_sym_8598 w.1, smul_pow, smul_mul_smul_comm, ← pow_succ', Nat.sub_add_cancel w.1, smul_smul, hz,
    div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ n0) h_step_5294)), map_smul, smul_mul_smul_comm, mul_comm z, map_mul, map_pow]
  exact congrArg _ (by ring)

end aux_sym_6671.aux_sym_7103.P
