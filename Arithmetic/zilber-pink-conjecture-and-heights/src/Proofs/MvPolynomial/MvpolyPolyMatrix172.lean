import Proofs.MvPolynomial.MvpolyPolyLaurent11
import Proofs.Valuation.ValuationMvpolyMatrix8
import Proofs.Derivation.DerivationMatrixDetDefs2
import Proofs.Polynomial.PolyMatrixDetEq56

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390
open Matrix aux_sym_4504 aux_sym_4504.K aux_sym_4504.A aux_sym_4504.aux_sym_6424 AuxStruct54
open Lie (AuxNs120)
open aux_sym_7836 (AuxNs4060)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 Over auxDef_12172)
open Ideal (mem_span_singleton)

section
variable {P : ∀ {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime], aux_sym_6649 D C p → ℕ → Prop}
  {Q : ∀ {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime], aux_sym_6649 D C p → Prop}
theorem aux_decl_580 (h : ∀ D C p [Fact p.Prime] (e : aux_sym_6649 D C p), Top.auxDef_13952 D → 3 < p → Q e) : primeDef_117 fun e _ => Q e :=
  fun D C _ s => ⟨3, three_pos, fun p _ e _ l => h D C p e s l⟩
theorem aux_lem_24481 (h : primeDef_117 P) (k : primeDef_117 fun e _ => ∀ c, P e c → Q e) : primeDef_117 fun e _ => Q e := fun D C g s =>
  let ⟨c, _, h⟩ := h D C g s
  let ⟨c', _, k⟩ := k D C g s
  ⟨c + c', by omega, fun p _ e u l => k p e u (by omega) c (h p e u (by omega))⟩
end
theorem aux_sym_8164 (s : aux_sym_4504.AuxStruct242) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i
  have := (s.s.w i).2
  rw [abs_le]
  omega
theorem toE {P : ∀ {p : ℕ}, Loc p → ℕ → Prop} (h : auxDef_3532 P) : primeDef_117 fun e c => P e.toLoc c := fun _ _ g _ =>
  (h g.toAuxStruct242).imp fun _ h => ⟨h.1, fun p _ e u l => h.2 p e.toLoc (congrArg AuxStruct292.toAuxStruct242 u) l⟩
theorem toP {P : ∀ (_ : ℕ) {n l : ℕ}, AuxNs4060 n l → (Fin l → ℤ) → aux_sym_5566.AuxStruct24 l → ℕ → Prop} (h : auxDef_4276 P) :
    auxDef_3532 fun {p} e c => P p e.H e.μ ⊤ c := fun s => (h _ _ s.H s.hH.1).imp fun c h => ⟨h.1, fun p e u l => by
  subst u
  exact h.2 ⊤ p e.μ e.v.hp.1 l (aux_sym_8164 e.toAuxStruct242)⟩

variable {p : ℕ}
theorem aux_sym_8840 (w : auxDef_6781) (e : Loc p) : aux_sym_4396 p e.W := by
  obtain ⟨⟨-, h, m⟩, pa, -, -, -, ac, -⟩ := w.2 p e
  have m' : IsLocalRing.maximalIdeal e.W = aux_sym_6695 p e.W :=
    m.trans (congrArg (fun a => Ideal.span {a}) (Subtype.ext (e.hϖ.trans (map_natCast e.W.subtype p).symm)))
  refine ⟨e.v.hp.1, pa, m' ▸ IsLocalRing.maximalIdeal.isMaximal _, fun f aux_sym_1403 d => ?_⟩
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (f.map (IsLocalRing.residue _)) (by rw [aux_sym_1403.degree_map]; exact d.ne')
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
  rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_hom, IsLocalRing.residue_eq_zero_iff, m'] at ha
  exact ⟨a, mem_span_singleton.1 ha⟩
theorem aux_injective_lem_273 (e : Loc p) : Function.Injective e.ι := fun _ _ h =>
  have := congrArg Subtype.val h
  Subtype.ext (Subtype.ext this)
theorem aux_lem_18726 (e : Loc p) {a b : e.W} (h : e.ι a ∣ e.ι b) : a ∣ b := by
  obtain ⟨w, h⟩ := h
  have h' := congrArg Subtype.val h
  by_cases z : a.1 = 0
  · rw [show a = 0 from Subtype.ext z, map_zero, zero_mul, map_eq_zero_iff _ (aux_injective_lem_273 e)] at h
    exact h ▸ dvd_zero a
  refine ⟨⟨b.1 / a.1, ?_⟩, Subtype.ext (mul_div_cancel₀ _ z).symm⟩
  change ((b.1 / a.1 : e.K) : ℂ) ∈ e.w.V
  rw [Subfield.coe_div, show (b.1 : ℂ) = a.1 * w from h', mul_div_cancel_left₀ _ fun u => z (Subtype.ext u)]
  exact w.2

section
variable {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V V' T : aux_sym_8950 p W m}
theorem aux_lem_465 (h : AuxNs4262 p A) {f : A} (k : ∀ i : ℕ, (p : A) ^ i ∣ f) : f = 0 := h.2.haus f fun i => SModEq.zero.2 (by
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, mem_span_singleton]; exact k i)
theorem aux_lem_11361 (h : IsAdicComplete (aux_sym_6695 p A) A) {a b : A} (u : IsUnit a) (k : (p : A) ∣ b - a) : IsUnit b := by
  have := u.mul (Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ (mem_span_singleton.2 k)) u.unit⁻¹.1)
  rwa [mul_add, mul_left_comm, u.mul_val_inv, mul_one, mul_one, sub_add_cancel] at this
theorem aux_lem_4324 (h : AuxNs4262 p A) (m : (aux_sym_6695 p A).IsMaximal) {a : A} (k : ¬ (p : A) ∣ a) : IsUnit a := by
  obtain ⟨b, c, u, e⟩ := m.exists_inv (mt mem_span_singleton.1 k)
  exact isUnit_of_mul_isUnit_right (aux_lem_11361 h.2 isUnit_one (b := b * a) (by
    rw [← e, sub_add_cancel_left, dvd_neg]; exact mem_span_singleton.1 u))
theorem aux_lem_25522 (f : A →+* B) {a : A} {i : ℕ} (h : (p : A) ^ i ∣ a) : (p : B) ^ i ∣ f a := by simpa using map_dvd f h
theorem of_ring_hom_lem_150 (f : A →+* B) {a : A} (h : (p : A) ∣ a) : (p : B) ∣ f a := by simpa using map_dvd f h
theorem aux_lem_2370 {f : A →+* B} (s : aux_sym_305 p f) (r : IsRegular (p : B)) (i : ℕ) : ∀ a, (p : B) ^ i ∣ f a → (p : A) ^ i ∣ a := by
  induction i with
  | zero => simp
  | succ i ih =>
    rintro a ⟨c, h⟩
    obtain ⟨a, rfl⟩ := s a ⟨p ^ i * c, by rw [h]; ring⟩
    rw [map_mul, map_natCast, pow_succ', mul_assoc] at h
    exact pow_succ' (p : A) i ▸ mul_dvd_mul_left _ (ih a ⟨c, r.1 h⟩)
theorem injective_of_ring_hom_lem_12 {f : A →+* B} (s : aux_sym_305 p f) (h : AuxNs4262 p A) (r : IsRegular (p : B)) : Function.Injective f :=
  (injective_iff_map_eq_zero f).2 fun a z => aux_lem_465 h fun i => aux_lem_2370 s r i a (z ▸ dvd_zero _)
theorem of_ring_hom_lem_176 (m : (aux_sym_6695 p A).IsMaximal) (n : aux_sym_6695 p B ≠ ⊤) (f : A →+* B) : aux_sym_305 p f := fun _ h => mem_span_singleton.1
  ((m.eq_of_le (Ideal.comap_ne_top f n) (aux_sym_6671.aux_sym_6522.aux_le_lem f)).ge (mem_span_singleton.2 h))
theorem AuxNs2954.comp {η : R →+* S} {θ : S →+* A} : AuxNs2954 p η → AuxNs2954 p θ → AuxNs2954 p (θ.comp η) := fun ⟨f, a, b⟩ ⟨g, c, d⟩ =>
  ⟨g.comp f, RingHom.Etale.stableUnderComposition f g a c, by
    rw [RingHom.comp_assoc, b, ← RingHom.comp_assoc, d, RingHom.comp_assoc]⟩
theorem ring_hom_lem_20 : AuxNs2954 p (RingHom.id A) := ⟨.id _, .of_bijective Function.bijective_id, rfl⟩
theorem aux_sym_8272.comp {φ ψ χ} {i : R →+* S} {k : S →+* A} (a : aux_sym_8272 p φ ψ i) (b : aux_sym_8272 p ψ χ k) : aux_sym_8272 p φ χ (k.comp i) :=
  ⟨b.1, b.2.1, b.2.2.1, by rw [← RingHom.comp_assoc, b.2.2.2.1, RingHom.comp_assoc, a.2.2.2.1, RingHom.comp_assoc],
    a.2.2.2.2.comp b.2.2.2.2⟩
theorem aux_sym_8272.self {φ ψ} {i : R →+* S} (a : aux_sym_8272 p φ ψ i) : aux_sym_8272 p ψ ψ (RingHom.id S) := ⟨a.1, a.2.1, a.2.2.1, rfl, ring_hom_lem_20⟩
theorem aux_sym_8272.aux_decl_279 {φ ψ} {i : R →+* S} (o : aux_sym_8272 p φ φ (RingHom.id R)) (a : aux_sym_8272 p φ ψ i) : aux_sym_305 p i := of_ring_hom_lem_176 o.2.1 a.2.1.ne_top i
abbrev aux_sym_8950.up (U : aux_sym_8950 p W m) (i : U.S →+* B) (h : AuxNs4262 p B) (k : AuxNs2954 p i) : aux_sym_8950 p W m :=
  ⟨B, i.comp U.j, fun l => i (U.t l), h, MvPolynomial.comp_eval₂Hom U.j U.t i ▸ U.aux_sym_4369.comp k⟩
theorem aux_sym_10576.aux_decl_6 : aux_sym_10576 U U (RingHom.id _) := ⟨rfl, fun _ => rfl⟩
theorem aux_sym_10576.comp {π π'} (a : aux_sym_10576 U V π) (b : aux_sym_10576 V T π') : aux_sym_10576 U T (π'.comp π) :=
  ⟨by rw [RingHom.comp_assoc, a.1, b.1], fun i => (congrArg π' (a.2 i)).trans (b.2 i)⟩
theorem aux_sym_10576.aux_sym_4775 {π} (a : aux_sym_10576 U V π) (z : V.S →+* A) : (z.comp π).comp U.j = z.comp V.j := by rw [RingHom.comp_assoc, a.1]
theorem aux_sym_8950.aux_sym_10647.mono {𝒪 𝒪'} (h : U.aux_sym_10647 𝒪) (k : ∀ z ∈ U.aux_sym_4509, z ∈ 𝒪 → z ∈ 𝒪') : U.aux_sym_10647 𝒪' :=
  fun f u => h f fun z s o => u z s (k z s o)
variable (w : aux_sym_4396 p W)
include w
theorem aux_sym_5037 (aux_sym_5086 : aux_sym_7947) {𝒪} (h : U.aux_sym_10647 𝒪) {f g : U.S} (k : ∀ z ∈ U.aux_sym_4509, z ∈ 𝒪 → z f = z g) : f = g :=
  sub_eq_zero.1 (aux_lem_465 U.pad fun l => (aux_sym_5086 p W m U w).1 𝒪 h l _ fun z s o => by rw [map_sub, k z s o, sub_self]; exact dvd_zero _)
theorem aux_sym_8697 (aux_sym_5086 : aux_sym_7947) {𝒪} (h : U.aux_sym_10647 𝒪) {a b : Type} {f g : Matrix a b U.S} (k : ∀ z ∈ U.aux_sym_4509, z ∈ 𝒪 → f.map z = g.map z) : f = g :=
  Matrix.ext fun i j => aux_sym_5037 w aux_sym_5086 h fun z s o => congrFun₂ (k z s o) i j
theorem aux_sym_10405 (aux_sym_10091 : aux_sym_8415) (aux_sym_4847 : mvpolyDetRingHomDef) {π π'} (a : aux_sym_10576 U V π) (b : aux_sym_10576 U V' π') : ∃ (T : aux_sym_8950 p W m) (ρ : _) (ρ' : _), aux_sym_10576 V T ρ ∧ aux_sym_10576 V' T ρ' ∧
    ρ'.comp π' = ρ.comp π ∧ ∀ (A : Type) [CommRing A] (u : V.S →+* A) (v : V'.S →+* A), IsAdicComplete (aux_sym_6695 p A) A →
      v.comp π' = u.comp π → ∃ z : T.S →+* A, z.comp ρ = u ∧ z.comp ρ' = v := by
  obtain ⟨B, _, i, y, h1, h2, h3, h4⟩ := aux_sym_10091 p _ _ V.S π' w.1 V'.pad ((aux_sym_4847 p W m U w).1 _ _ b) π V.pad.1
  exact ⟨V.up i h1 h2, i, y, ⟨rfl, fun _ => rfl⟩, ⟨(b.aux_sym_4775 y).symm.trans ((congrArg (RingHom.comp · U.j) h3).trans (a.aux_sym_4775 i)), fun l =>
    (congrArg y (b.2 l)).symm.trans ((DFunLike.congr_fun h3 _).trans (congrArg i (a.2 l)))⟩, h3, fun A _ u v c e => (h4 A u v c e).exists⟩
theorem aux_sym_158 (aux_sym_4847 : auxDef_12116) (c : IsAdicComplete (aux_sym_6695 p A) A) (q : (aux_sym_6695 p A).IsPrime) (z : U.S →+* A) :
    ∃ (V : aux_sym_8950 p W m) (π : _) (z' : V.S →+* A), aux_sym_10576 U V π ∧ V.aux_sym_9049 ∧ z'.comp π = z := by
  obtain ⟨-, -, -, -, lo, n, ε, o, pr⟩ := aux_sym_4847 p W m U w
  obtain ⟨i, hi⟩ : ∃ i, z (ε i) ∉ aux_sym_6695 p A := not_forall.1 fun h => q.ne_top ((Ideal.eq_top_iff_one _).2 (by
    rw [← map_one z, ← o.complete, map_sum]; exact sum_mem fun i _ => h i))
  obtain ⟨V, π, h1, h2, h3, h4, h5⟩ := lo (ε i)
  obtain ⟨z', e, -⟩ := h5 A z c (aux_lem_11361 c isUnit_one (mem_span_singleton.1 ((q.mem_or_mem (by
    rw [mul_sub, ← map_mul, (o.idem i).eq, mul_one, sub_self]; exact zero_mem _)).resolve_left hi)))
  have e1 : π (ε i) = 1 := h2.mul_left_cancel (by rw [← map_mul, (o.idem i).eq, mul_one])
  have l : Ideal.span {(p : U.S), 1 - ε i} ≤ (aux_sym_6695 p V.S).comap π := Ideal.span_le.2 (by
    rintro _ (rfl | rfl) <;> simp [e1, Ideal.mem_span_singleton_self])
  simp only [e1, one_pow, one_mul, ← mem_span_singleton] at h3 h4
  refine ⟨V, π, z', h1, ⟨fun t => q.ne_top ((Ideal.eq_top_iff_one _).2 (map_one z' ▸ aux_sym_6671.aux_sym_6522.aux_le_lem z' ((Ideal.eq_top_iff_one _).1 t))),
    fun {a b} h => ?_⟩, e⟩
  obtain ⟨a', -, ha⟩ := h3 a
  obtain ⟨b', -, hb⟩ := h3 b
  obtain ⟨k, hk⟩ := h4 (a' * b') (by
    convert sub_mem (sub_mem h (Ideal.mul_mem_right b _ ha)) (Ideal.mul_mem_left _ (π a') hb) using 1
    rw [map_mul]; ring)
  have s : ∀ {A : Type} [CommRing A] {I : Ideal A} {a b : A}, a - b ∈ I → b ∈ I → a ∈ I := fun h k => (Submodule.sub_mem_iff_left _ k).1 h
  exact ((pr i).mem_or_mem (((pr i).mem_or_mem (Ideal.span_mono (by simp) hk)).resolve_left fun u => (pr i).ne_top
    ((Ideal.eq_top_iff_one _).2 (s (Ideal.subset_span (Or.inr rfl)) ((pr i).mem_of_pow_mem _ u))))).imp
    (fun u => s ha (l u)) fun u => s hb (l u)
end

section
variable {n l m m' : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing B]
  {a : AuxStruct76 n m R} {b : AuxStruct76 n m' R'} {g g' G G' G'' : aux_sym_5046 n A} {φ : A →+* A}
theorem aux_decl_274 (h : AuxNs120 H.L g) : auxDef_3608 H ⊤ g := ⟨h, fun _ _ _ => AddSubgroup.mem_top _⟩
theorem aux_sym_1904 (h : IsUnit g) : IsUnit g.det := (isUnit_iff_isUnit_det g).1 h
theorem aux_lem_18129 {x : R →+* A} {ψ} {z : A →+* B} (h : aux_sym_7528 p H a φ x G) (e : z.comp φ = ψ.comp z) : aux_sym_7528 p H a ψ (z.comp x) (G.map z) := by
  obtain ⟨Y, t, rfl⟩ := h
  have := aux_sym_6671.aux_sym_6522.of_ideal_ring_hom_lem_14 z (aux_sym_6671.aux_sym_6522.aux_le_lem z) t
  rw [← RingHom.comp_assoc x φ, e] at this
  exact ⟨_, this, Matrix.map_mul⟩
theorem of_ring_hom_lem_214 {ψ} {z : A →+* B} (h : AuxNs4985 φ G G' g) (e : z.comp φ = ψ.comp z) : AuxNs4985 ψ (G.map z) (G'.map z) (g.map z) := by
  rw [AuxNs4985, ← Matrix.map_mul, h, Matrix.map_mul, Matrix.map_map, Matrix.map_map, ← RingHom.coe_comp, e, RingHom.coe_comp]
theorem aux_lem_2262 (h : AuxNs4985 φ G G' g) (k : AuxNs4985 φ G' G'' g') : AuxNs4985 φ G G'' (g' * g) := by
  rw [AuxNs4985, ← mul_assoc, k, mul_assoc, h, Matrix.map_mul, mul_assoc]
theorem aux_lem_28022 (u : IsUnit g) (h : AuxNs4985 φ G G' g) : AuxNs4985 φ G' G g⁻¹ := by
  rw [AuxNs4985, ← mul_nonsing_inv_cancel_right g G' (aux_sym_1904 u), h, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ (aux_sym_1904 u),
    Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]
theorem aux_lem_9328 {d x y} (u : IsUnit g) (h : derivationRingHomSumDef H a b d x y g) : derivationRingHomSumDef H b a d y x g⁻¹ := by
  have e := aux_sym_6671.aux_sym_6522.aux_sym_10149.aux_eq_lem_12750 d g⁻¹ g
  have i := nonsing_inv_mul _ (aux_sym_1904 u)
  have j := mul_nonsing_inv _ (aux_sym_1904 u)
  rw [i, show (1 : aux_sym_5046 n A).map d = 0 from Matrix.ext fun i j => by simp [one_apply, apply_ite d]] at e
  unfold derivationRingHomSumDef at h ⊢
  generalize ad H.L A _ = s at h ⊢
  generalize ad H.L A _ = t at h ⊢
  linear_combination (norm := noncomm_ring) i * s * g⁻¹ - e * g⁻¹ - g⁻¹ * h * g⁻¹ - (g⁻¹.map d + g⁻¹ * t) * j
theorem aux_lem_29681 (d : Fin n → A) : AuxNs6441 H μ (diagonal d) := fun _ _ h => diagonal_apply_ne _ fun e => h.ne (e ▸ rfl)
theorem aux_lem_16016 (u : IsUnit g) (f : AuxNs6441 H μ g) (f' : AuxNs6441 H μ G') (h : AuxNs4985 φ G G' g) : AuxNs6441 H μ G := by
  rw [← nonsing_inv_mul_cancel_right g G (aux_sym_1904 u), aux_lem_28022 u h]
  exact aux_sym_3805 (aux_sym_3805 (aux_decl_667 (aux_lem_100 f (aux_sym_1904 u)) φ) f') f
theorem aux_eq_lem_5265 {S : Subring A} (h : g ∈ aux_sym_5566.T H S) : ∃ d, g = diagonal d := by
  induction h using Submonoid.closure_induction with
  | mem _ h => obtain ⟨ν, u, -, -, rfl⟩ := h; exact ⟨_, rfl⟩
  | one => exact ⟨_, rfl⟩
  | mul _ _ _ _ a b => obtain ⟨d, rfl⟩ := a; obtain ⟨d', rfl⟩ := b; exact ⟨_, diagonal_mul_diagonal d d'⟩
theorem eq_of_ring_hom_lem_414 (f : A →+* B) (N : ℕ) (ν) : (aux_sym_2809 p H μ N ν A).map f = aux_sym_2809 p H μ N ν B := by
  rw [aux_sym_2809, diagonal_map (map_zero f)]; simp [aux_sym_2809]
theorem eq_of_ring_hom_lem_158 (f : A →+* B) : aux_decl_814 H μ (G.map f) = f (aux_decl_814 H μ G) := (f.map_det _).symm
theorem aux_lem_23276 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (r : IsRegular (p : A)) (h : aux_sym_1456 p H μ ⊤ G) (f : AuxNs6441 H μ G) : IsUnit (aux_decl_814 H μ G) := by
  obtain ⟨g, a, rfl⟩ := h
  have f' := aux_lem_100 (fun i j l => (r.pow _).1 (((diagonal_mul _ g i j).symm.trans (f i j l)).trans (mul_zero _).symm)) (det_lem_27 a)
  refine isUnit_det_of_right_inverse (B := g⁻¹.submatrix Subtype.val Subtype.val) (Matrix.ext fun i j => ?_)
  rw [← submatrix_one _ Subtype.val_injective, ← mul_nonsing_inv g (det_lem_27 a), submatrix_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Fintype.sum_subtype_add_sum_subtype (fun i => H.wt i ⬝ᵥ μ = 1), Finset.sum_eq_zero (s := Finset.univ) fun (k : {i // ¬ _}) _ => by
      rw [f' k j (j.2.symm ▸ (abs_le.1 (w k)).2.lt_of_ne k.2), mul_zero], add_zero]
  simp [aux_sym_2935, i.2]
end

variable {D : AuxStruct54} {𝒞 : D.AuxNs171} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {α β : aux_sym_5046 D.n ℚ} {d L L' N : ℕ} {A B : Type} [CommRing A] [CommRing B]
  {a a' : aux_sym_9729 e L} {b : aux_sym_9729 e L'} {κ : aux_sym_5046 D.n (aux_sym_1633 p)} {y : aux_sym_3583 D.n ℝ}
theorem aux_sym_561 {r s t : Type} [Fintype s] (g : Matrix r s e.W) (h : Matrix s t e.W) : aux_sym_4323 e (g * h) = aux_sym_4323 e g * aux_sym_4323 e h :=
  Matrix.map_mul (f := e.w.V.subtype.comp e.ι)
theorem aux_eq_lem_13763 (z : A →+* B) (j x x' Γ f) : z (val e a a' j x x' Γ f) = val e a a' (z.comp j) (z.comp x) (z.comp x') (Γ.map z) f :=
  (MvPolynomial.hom_eval₂ f j z _).trans (congrArg (f.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl)))
theorem aux_lem_19745 (h : ∀ x ∈ e.𝔱, α *ᵥ x = x) : aux_sym_79 α D.y₀ = D.y₀ := (Submodule.span_le (p := LinearMap.eqLocus
    (α.map (Rat.cast : ℚ → ℝ)).mulVecLin LinearMap.id)).2 (by
  rintro _ ⟨x, u, rfl⟩
  exact funext fun i => ((Rat.castHom ℝ).map_mulVec α x i).symm.trans (congrArg _ (congrFun (h x u) i))) e.aux_sym_7269.1.2.2
theorem eq_zero_of_complex_lem_74 (h : aux_sym_10430 D D d α) {x : aux_sym_3583 D.n ℂ} (c : ∀ y ∈ D.X, D.aux_sym_905 y *ᵥ x = 0) : ∀ y ∈ D.X, D.aux_sym_905 y *ᵥ aux_decl_38 α *ᵥ x = 0 := fun y u => by
  have i := c _ ((aux_lem_33225 h).2.1.2 y u)
  have k : ∀ z, aux_decl_38 α * ad D.L ℂ z = ad D.L ℂ (aux_decl_38 α *ᵥ z) * aux_decl_38 α := B.aux_lem_29620 (Rat.castHom ℂ) h.2.1.1
  have t : aux_decl_38 α⁻¹ *ᵥ aux_sym_135 y = aux_sym_135 (aux_sym_79 α⁻¹ y) := funext fun i => by simp [aux_decl_38, aux_sym_79, aux_sym_135, mulVec, dotProduct]
  rw [AuxStruct54.aux_sym_905, ← one_mulVec (aux_sym_135 y), ← aux_eq_lem_4216 h, ← mulVec_mulVec, mulVec_mulVec x, ← k, ← mulVec_mulVec, t]
  exact (congrArg _ i).trans (mulVec_zero _)
theorem aux_lem_21280 (h : aux_sym_10430 D D d β) (u : auxDef_12172 e.w D α) (v : auxDef_12172 e.w D β) : auxDef_12172 e.w D (α * β) := fun x c => by
  rw [aux_eq_lem_12289, ← mulVec_mulVec]
  exact (v x c).trans (u _ (eq_zero_of_complex_lem_74 h c))
theorem aux_lem_23255 (h : AuxStruct26 D p β) : auxDef_12172 e.w D β := by
  obtain ⟨d, c, h⟩ := h
  have k : ∀ β, aux_sym_10430 D D d β → ∀ x : aux_sym_3583 D.n ℂ, (∀ i, x i ∈ e.w.V) → ∀ i, (aux_decl_38 β *ᵥ x) i ∈ e.w.V := fun β h x u i =>
    show ∑ j, aux_decl_38 β i j * x j ∈ e.w.V from sum_mem fun j _ => mul_mem (by
      obtain ⟨Z, z⟩ := (aux_iff_lem_2089.1 h).2.2.2.2.1
      obtain ⟨r, s, t⟩ := (Nat.isCoprime_iff_coprime.2 c).map (Int.castRingHom e.w.V)
      obtain ⟨w, q⟩ := (isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one t).resolve_right fun q =>
        e.w.lt.ne (by simpa using (e.w.V.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_right q)))).exists_left_inv
      have q' : (w : ℂ) * d = 1 := by simpa using congrArg e.w.V.subtype q
      have z' : (Z i j : ℂ) = d * β i j := by exact_mod_cast (congrFun₂ z i j : (Z i j : ℚ) = d * β i j)
      rw [show aux_decl_38 β i j = w * Z i j by rw [z', ← mul_assoc, q', one_mul]; rfl]
      exact mul_mem w.2 (intCast_mem _ _)) (u j)
  exact fun x _ => ⟨k β h x, fun u => by simpa only [mulVec_mulVec, aux_eq_lem_10626 h, one_mulVec] using k _ (aux_lem_33225 h) _ u⟩
theorem aux_lem_9974 (h : aux_sym_10430 D D d α) (u : auxDef_12172 e.w D α) (N : ℕ) : aux_sym_10430 D D (d ^ N) (α ^ N) ∧ auxDef_12172 e.w D (α ^ N) := by
  induction N with
  | zero => exact ⟨aux_lem_5485, aux_lem_23255 ⟨1, Nat.coprime_one_left p, aux_lem_5485⟩⟩
  | succ N ih => rw [pow_succ, pow_succ]; exact ⟨aux_lem_5129 ih.1 h, aux_lem_21280 h ih.2 u⟩
theorem aux_eq_lem_2933 {β' τ h} (k : AuxNs6498.AuxNs104 e.w e.𝔱 3 h τ) (u : α * β = β' * (τ * e.δ ^ N)) : aux_sym_79 α (aux_sym_79 β D.y₀) = aux_sym_79 β' D.y₀ := by
  rw [← aux_lem_12298, u, aux_lem_12298, aux_lem_19745 (e := e) fun x m => ?_]
  rw [← mulVec_mulVec, show e.δ ^ N *ᵥ x = x from N.rec (one_mulVec x) fun N ih => by
    rw [pow_succ, ← mulVec_mulVec, e.aux_sym_9828.aux_sym_7902.2.1 x m, ih], k.2.1 x m]
theorem aux_lem_4515 {γ : aux_sym_5527 D.n} (g : γ ∈ D.aux_sym_5807 L) : aux_decl_482 e N α y → aux_decl_482 e N (aux_sym_5088 γ * α) y := fun ⟨d, β, β', τ, h, a, b, c, r⟩ =>
  ⟨d, β, aux_sym_5088 γ * β', τ, h, a, b, one_mul d ▸ aux_lem_5129 (aux_lem_11085 g) c, r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, by
    rw [mul_assoc, r.2.2.2.2.2, mul_assoc]⟩
theorem aux_decl_638 {E₀ M} {a a' : aux_sym_9729 e (3 * M)} {ξ aux_sym_444 Γ} (r : aux_sym_9152 e E₀) (c : M.Coprime p) (m : a ∈ e.𝒜 _) (m' : a' ∈ e.𝒜 _) (o : aux_decl_482 e N α y)
    (t : AuxNs2322 e N a a' κ α y ξ aux_sym_444 Γ) : auxDef_12172 e.w D α ∧ ∃ x x' ε ε' ν, ∃ s ∈ aux_sym_10331 e, ξ = e.ι.comp x ∧ aux_sym_444 = e.ι.comp x' ∧
      (∀ i, |e.H.wt i ⬝ᵥ ν| ≤ N) ∧ Γ = (ε'⁻¹ * (s * aux_sym_2809 p e.H e.μ N ν e.W * ε)).map e.ι ∧
      (AuxNs120 e.H.L ε ∧ AuxNs6441 e.H e.μ ε ∧ ∀ G, AuxNs3051 e a e.ringHomDef_149 x G → AuxNs4985 e.ringHomDef_149 G (aux_sym_2935 p e.H e.μ e.W) ε) ∧
      AuxNs120 e.H.L ε' ∧ AuxNs6441 e.H e.μ ε' ∧ ∀ G, AuxNs3051 e a' e.ringHomDef_149 x' G → AuxNs4985 e.ringHomDef_149 G (aux_sym_2935 p e.H e.μ e.W) ε' := by
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882, aux_sym_2799⟩ := o
  obtain ⟨-, -, E, E', u, u', w⟩ := t
  obtain ⟨⟨F, t, ht, f, rfl⟩, r⟩ := r
  obtain ⟨q, ν, s, hs, l, v⟩ := f.ty1 N τ ⟨h, aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882⟩
  obtain ⟨x, ε, e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595⟩ := r M c a m β ξ E ⟨d, cd, hb⟩ u
  obtain ⟨x', ε', f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991⟩ := r M c a' m' β' aux_sym_444 E' ⟨d, cd, hb'⟩ (aux_eq_lem_2933 aux_sym_9003 aux_sym_2799 ▸ u')
  have k := aux_lem_9974 f.del.1 f.del.2 N
  refine ⟨?_, x, x', ε, ε', ν, s, hs, e1, f1, l, Matrix.map_injective e.w.V.subtype_injective (eq_of_complex_lem_511 u ?_), ⟨e2, aux_sym_7858, aux_sym_6595⟩, f2, aux_sym_2616, aux_sym_3991⟩
  · rw [← mul_one α, ← aux_eq_lem_8832 hb, ← mul_assoc, aux_sym_2799]
    exact aux_lem_21280 (aux_lem_33225 hb) (aux_lem_21280 (aux_lem_5129 aux_sym_6212 k.1) (aux_lem_23255 ⟨d, cd, hb'⟩) (aux_lem_21280 k.1 q k.2)) (aux_lem_23255 ⟨d, cd, aux_lem_33225 hb⟩)
  obtain ⟨t, rfl⟩ := aux_eq_lem_5265 ht
  obtain ⟨s, rfl⟩ := aux_eq_lem_5265 hs.1
  have cm : diagonal t * aux_sym_4323 e (diagonal s * aux_sym_2809 p e.H e.μ N ν e.W) = aux_sym_4323 e (diagonal s * aux_sym_2809 p e.H e.μ N ν e.W) * diagonal t := by
    rw [aux_sym_2809, diagonal_mul_diagonal, show aux_sym_4323 e (diagonal _) = _ from diagonal_map (map_zero (e.w.V.subtype.comp e.ι))]
    exact commute_diagonal _ _
  have i : aux_sym_4323 e ε'⁻¹ * aux_sym_4323 e ε' = 1 := by
    rw [← aux_sym_561, nonsing_inv_mul _ (aux_sym_1904 f2.1)]; exact map_one (e.w.V.subtype.comp e.ι).mapMatrix
  change _ = aux_sym_4323 e _ * E
  rw [← w, ← mul_one α, ← aux_eq_lem_8832 hb, ← mul_assoc, aux_sym_2799, ← Matrix.one_mul E', ← i, aux_eq_lem_12289, aux_eq_lem_12289, Matrix.mul_assoc _ _ E', Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ * E'), ← Matrix.mul_assoc (_ * E'), aux_sym_9157, Matrix.mul_assoc _ (aux_sym_4323 e F), ← Matrix.mul_smul, ← Matrix.smul_mul,
    ← Matrix.mul_smul, v, aux_sym_561 _ F, ← Matrix.mul_assoc _ _ (aux_sym_4323 e F), cm, Matrix.mul_assoc _ _ (aux_sym_4323 e F), ← aux_sym_755, aux_sym_561 ε'⁻¹, aux_sym_561 _ ε]
  simp only [Matrix.mul_assoc, aux_eq_lem_4216 hb, Matrix.mul_one]
theorem aux_eq_lem_8421 (h3 : 3 < p) (l : 3 ∣ L) {η g ξ E} (o : Over a b η g α) (h : a.aux_sym_7508 ξ y E) :
    ∃ E', b.aux_sym_7508 (ξ.comp η) (aux_sym_79 α y) E' ∧ E' * aux_decl_38 α = (g.1.map ξ).map e.w.V.subtype * E := by
  obtain ⟨F, F', u, u', w⟩ := o.2.2.2 ξ y E h
  rw [aux_sym_9219 h3 l u h, Nat.cast_one, one_smul] at w
  exact ⟨F', u', w⟩
theorem aux_lem_7767 {η g} (o : Over a b η g α) : AuxNs120 e.H.L g.1 ∧ AuxNs6441 e.H e.μ g.1 :=
  ⟨⟨g.isUnit, fun x => e.hH.2.1 ▸ (one_smul _ _).symm.trans (o.2.2.1 x)⟩, fun i j h => o.2.1 i j (by
    have := e.hH.2.2 i
    have := e.hH.2.2 j
    rw [Fin.lt_def]
    omega)⟩
theorem of_ring_hom_lem_64 {η g φ} (k : (e.aux_sym_78 a φ).AuxNs149 p e.H e.μ ⊤) (o : Over a b η g α) (h : AuxNs4262 p A) (x : a.R →+* A) :
    aux_sym_6424 a b x (x.comp η) (g.1.map x) := fun _ φ' d =>
  have := h.2
  (aux_sym_6671.aux_sym_6522.aux_sym_3139 k).aux_lem_31348 (b := e.aux_sym_78 b φ') (Ideal.mem_span_singleton_self _) (fun i => by
    have := o.1 i
    rw [← e.hH.2.1] at this
    simpa [derivationRingHomSumDef, aux_sym_6649.aux_sym_78, a.dt, ite_smul] using this) d

end aux_sym_6671.aux_sym_6390
