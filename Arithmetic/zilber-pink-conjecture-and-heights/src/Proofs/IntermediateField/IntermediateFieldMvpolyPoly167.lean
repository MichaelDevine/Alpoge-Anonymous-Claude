import Proofs.Complex.ComplexMod4
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly144
import Proofs.Matrix.MatrixDetSubgroupNeZero3
import Proofs.Matrix.MatrixDetLinearMap21
import Proofs.Polynomial.PolyMatrixDetLe6

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.G
open aux_sym_6671 aux_sym_6671.AuxStruct23 aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6279 Matrix MvPolynomial Set aux_sym_4729.U.aux_sym_3755
open aux_sym_3620 (AuxNs6792 AuxNs781)
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_4243 AuxNs39)
variable {D D' E : AuxStruct54} {M R d δ : ℕ} {K : IntermediateField ℚ ℂ} {κ : Type} [Fintype κ]

section
omit [Fintype κ]
variable {x y z : κ → ℂ}
theorem aux_lem_7253 (h : aux_sym_5591 x y) : aux_sym_5591 y x := let ⟨s, a, e⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem aux_lem_29024 (h : aux_sym_5591 x y) (h' : aux_sym_5591 y z) : aux_sym_5591 x z :=
  let ⟨s, a, e⟩ := h; let ⟨t, b, e'⟩ := h'; ⟨t * s, mul_ne_zero b a, by rw [e', e, mul_smul]⟩
theorem aux_iff_lem_698 {c} (a : x c ≠ 0) (aux_sym_3129 : y ≠ 0) : aux_sym_5591 x y ↔ ∀ i, eval y (X i - C (x i / x c) * X c) = 0 := by
  simp only [map_sub, map_mul, eval_X, eval_C, sub_eq_zero]
  refine ⟨fun ⟨s, _, e⟩ i => by simp only [e, Pi.smul_apply, smul_eq_mul]; field_simp, fun h => ?_⟩
  have e : y = (y c / x c) • x := funext fun i => by rw [h i, Pi.smul_apply, smul_eq_mul]; ring
  exact ⟨_, fun b => aux_sym_3129 (by rw [e, b, zero_smul]), e⟩
theorem aux_lem_6595 {S : Subfield ℂ} {a : ℂ} (h : a ∈ S) (i c : κ) : AuxNs781 S 1 (X i - C a * X c) := by
  classical
  have k : ∀ (i : κ) m, (X i : MvPolynomial κ ℂ).coeff m ∈ S := fun i m => by
    rw [X, coeff_monomial]
    split_ifs
    exacts [one_mem _, zero_mem _]
  exact ⟨⟨1, le_rfl, (isHomogeneous_X ℂ i).sub (isHomogeneous_C_mul_X a c)⟩, fun m => by
    rw [coeff_sub, coeff_C_mul]; exact sub_mem (k i m) (mul_mem h (k c m))⟩
end
theorem mem_of_ring_hom_complex_lem_5 {B : Type} {Y V : Set B} {θ : B → κ → ℂ} {S : Set ℂ} (h : AuxNs6792 Y θ S δ V) {σ : ℂ ≃+* ℂ} (f : ∀ z ∈ S, σ z = z)
    {a b} (u : a ∈ V) (w : b ∈ Y) (p : aux_sym_5591 (fun i => σ (θ a i)) (θ b)) : b ∈ V := by
  obtain ⟨T, t, rfl⟩ := h
  obtain ⟨s, -, e⟩ := p
  refine ⟨w, fun P m => ?_⟩
  obtain ⟨⟨k, -, q⟩, c⟩ := t P m
  have := (map_eval σ.toRingHom _ P).symm.trans ((congrArg _ (u.2 P m)).trans (map_zero _))
  rw [show map σ.toRingHom P = P from MvPolynomial.ext _ _ fun n => (coeff_map _ _ _).trans (f _ (c n))] at this
  rw [e]
  exact (aux_eq_lem_10476 q s _).trans (mul_eq_zero_of_right _ this)
theorem aux_lem_4984 (h : AuxNs317 d K) : Countable K.toSubfield ∧ 0 < d := by
  obtain ⟨m, t, L, -, h1, h2, rfl⟩ := h
  have : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max
    (IntermediateField.adjoin ℚ (range t)) L).trans (max_le ((IntermediateField.cardinalMk_adjoin_le _ _).trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)) le_rfl))
  exact ⟨this, Module.finrank_pos.trans_le h2⟩
theorem aux_le_lem_6190 (fl : aux_sym_4729.K.auxDef_9620) (b : aux_sym_6058 R) (h : AuxNs317 d K) : ∃ K', AuxNs317 (d * A 1 R) K' ∧ K ≤ K' ∧ ∀ z, aux_sym_1701 R z → z ∈ K' := by
  obtain ⟨-, -, ζ, ⟨P, p0, p1, -, p2⟩, i, e, -⟩ := fl R {z | aux_sym_1701 R z} b fun _ => id
  obtain ⟨m, t, L, a1, a2, a3, rfl⟩ := h
  have j : IsIntegral (IntermediateField.adjoin ℚ (range t)) ζ := i.tower_top
  have := IntermediateField.adjoin.finiteDimensional j
  exact ⟨_, ⟨m, t, L ⊔ IntermediateField.adjoin _ {ζ}, a1, IntermediateField.finiteDimensional_sup _ _,
    (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul a3 ((IntermediateField.adjoin.finrank j).trans_le
      ((Polynomial.natDegree_le_of_dvd (minpoly.dvd _ ζ ((Polynomial.aeval_map_algebraMap _ ζ P).trans p2))
        (Polynomial.map_ne_zero_iff (RingHom.injective_int _) |>.2 p0)).trans (Polynomial.natDegree_map_le.trans p1)))), rfl⟩,
    fun _ u => le_sup_left (a := L) u, fun z u => (IntermediateField.adjoin_simple_le_iff
      (K := (L ⊔ IntermediateField.adjoin _ {ζ}).restrictScalars ℚ)).2 (le_sup_right (a := L) (IntermediateField.mem_adjoin_simple_self _ ζ)) (e.ge (IntermediateField.subset_adjoin ℚ _ u))⟩
theorem aux_sym_6826 {x y n m a : ℕ} (h_step_28263 : 3 ≤ y) (h : x ≤ y ^ n) (l : m ≤ a) : (x + 2) ^ m ≤ y ^ ((n + 1) * a) := by
  have := Nat.one_le_pow n y (by omega)
  rw [pow_mul]
  exact (Nat.pow_le_pow_left (by rw [pow_succ]; nlinarith) m).trans (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) l)
theorem of_complex_lem_606 {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯} (lv : F.aux_sym_3085) (B : D.Base M θ 𝒯) {p} (u : p ∈ D.X) : AuxNs6792 D.X θ univ 1 (aux_sym_1032 (D.aux_sym_5807 M) {p}) := by
  obtain ⟨c, a⟩ := Function.ne_iff.1 (B.model.ne p u)
  refine ⟨_, forall_mem_range.2 fun i => aux_lem_6595 (S := ⊤) (a := θ p i / θ p c) trivial i c, Set.ext fun y => ⟨?_, fun w =>
    ((B.sep p u y w.1).1 ((aux_iff_lem_698 a (B.model.ne y w.1)).2 (forall_mem_range.1 w.2))).imp fun _ k => ⟨k.1, p, rfl, k.2⟩⟩⟩
  rintro ⟨γ, g, _, rfl, rfl⟩
  have w := aux_sym_9938 lv g u
  exact ⟨w, forall_mem_range.2 ((aux_iff_lem_698 a (B.model.ne _ w)).1 ((B.sep _ u _ w).2 ⟨γ, g, rfl⟩))⟩
theorem of_complex_lem_707 (lv : F.aux_sym_3085) (fr : auxDef_9268) (ho : complexContinuousNormDef_2) {r : ℕ} {θ : Fin r → aux_sym_2504 D.L D.y₀ → ℂ} {ζ} (m : AuxNs400 D.L D.y₀ θ M R ζ) {p}
    (h : Over D.L D.y₀ θ K p) : mvpolyComplexCoeffDef_13 D.L D.y₀ θ K (1 : ℕ) (aux_sym_1032 (D.aux_sym_5807 M) {p}) := by
  obtain ⟨e, e0, e1, e2, -⟩ := aux_sym_6412.aux_sym_7086 (Γ := D.aux_sym_5807 M) lv fr ho fun _ u => aux_mem_lem_1826 lv (aux_decl_416 lv u)
  obtain ⟨k, -, -, f, -⟩ := m.form
  choose φ f1 f2 using fun i => e2 _ k (f i)
  have q : ∀ y ∈ D.X, ∀ x, x ∈ aux_decl_194 D.L D.y₀ θ {y} ↔ aux_sym_5591 (fun i => φ i y) x := fun y u x =>
    have o : ∀ G, AuxNs564 D.L D.y₀ y G → aux_sym_5591 (fun i => θ i G) fun i => φ i y := fun G g =>
      ⟨_, pow_ne_zero k (e0 y G g), funext fun i => (f2 i y G g).symm.trans (mul_comm _ _)⟩
    ⟨fun ⟨_, a, G, g, s⟩ => aux_lem_29024 (aux_lem_7253 (o G (a ▸ g))) s, fun s => (e1 y u).elim fun G g => ⟨y, rfl, G, g, aux_lem_29024 (o G g) s⟩⟩
  have r : ∀ x : Fin r → ℂ, aux_sym_5591 x x := fun x => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have n : ∀ y ∈ D.X, ∀ x ∈ aux_decl_194 D.L D.y₀ θ {y}, x ≠ 0 := fun y u x ⟨_, a, b⟩ z => m.ne ⟨_, a ▸ u, z ▸ b⟩
  have n' := fun y u => n y u _ ((q y u _).2 (r _))
  obtain ⟨c, a⟩ := Function.ne_iff.1 (n' p h.1)
  replace a := fun {y} => aux_iff_lem_698 (x := fun i => φ i p) (y := y) a
  refine ⟨_, forall_mem_range.2 fun i => let t := aux_lem_6595 (S := K.toSubfield) (h.2 _ ((q p h.1 _).2 (r _)) i c) i c
    ⟨Nat.cast_le.2 (t.1.elim fun _ w => w.2.totalDegree_le.trans w.1), t.2⟩, Set.ext fun y => ⟨?_, fun w => ?_⟩⟩
  · rintro ⟨γ, g, _, rfl, rfl⟩
    have w := aux_sym_9938 lv g h.1
    have o := funext fun i => (f1 i).2.1 γ g _ h.1
    exact ⟨w, forall_mem_range.2 fun i x t => (a (n _ w x t)).1 (aux_lem_29024 ⟨_, fun z => n' _ w (o.trans
      (funext fun i => mul_eq_zero_of_left z _)), o⟩ ((q _ w x).1 t)) i⟩
  · have o := (a (n' y w.1)).2 fun i => w.2 _ ⟨i, rfl⟩ _ ((q y w.1 _).2 (r _))
    exact (m.sep p h.1 y w.1 (Set.ext fun x => (q p h.1 x).trans (Iff.trans ⟨aux_lem_29024 (aux_lem_7253 o), aux_lem_29024 o⟩
      (q y w.1 x).symm))).imp fun _ t => ⟨t.1, p, rfl, t.2⟩
theorem aux_lem_25898 (n1 : aux_sym_9078.F.aux_sym_10678) (aux_sym_6806 : aux_sym_9078.F.aux_sym_8323) (lv : F.aux_sym_3085) (aux_sym_10622 : auxDef_4396) (aux_sym_6886 : auxDef_11677) (fr : auxDef_12162) (al : auxDef_9491) (ms : auxDef_2683) {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯}
    (l : AuxNs34 M R) (sd : aux_sym_2788 D R) (B : D.Base M θ 𝒯) {ζ c k} (h : aux_sym_4729.F.intermediateFieldComplexDef_8 D M θ ζ c k) (f : AuxNs317 d K) (z : ζ ∈ K) {p}
    (v : AuxNs6792 D.X θ K δ (aux_sym_1032 (D.aux_sym_5807 M) {p})) : ∃ γ ∈ D.aux_sym_5807 M, AuxNs4273 (D.aux_decl_364 (aux_sym_47 γ p)) (((c δ 1 * d) ^ k + 2) ^ A 9 R) := by
  have g : D.aux_sym_5807 M ≤ D.aux_sym_5807 1 := fun _ u => aux_mem_lem_1826 lv (aux_decl_416 lv u)
  have cl := fun W => (fr D _ g W).trans ((aux_sym_6886 D _ g).2.1 W)
  have w := (cl _).2 ((aux_sym_10622 D M _ θ 𝒯 l.1 l.2.1 B _).1 (aux_lem_22682 v).1)
  have o : p ∈ aux_sym_1032 (D.aux_sym_5807 M) {p} := subset_of_subgroup_lem_4 _ _ rfl
  have i : ∀ Y, aux_sym_1032 (D.aux_sym_5807 M) Y = Y → p ∈ Y → aux_sym_1032 (D.aux_sym_5807 M) {p} ⊆ Y := fun Y a b _ ⟨γ, u, _, s, t⟩ => t ▸ of_subgroup_lem_10.1 a γ u _ (s ▸ b)
  obtain ⟨-, _, -, -, h⟩ := (h _ le_rfl g _ w).2 δ d 1 K one_pos f z v
  obtain ⟨-, _, s, T, t1, t2, rfl⟩ := h _ ⟨⟨w, ⟨p, o⟩, fun Y Z a b u => (u o).imp (i Y ((cl Y).1 a).2) (i Z ((cl Z).1 b).2)⟩,
    subset_rfl, fun _ _ a b => (a.2 b).elim⟩
  obtain ⟨γ, u, x, m, rfl⟩ := s.1.2 o
  have a : D.aux_sym_7570 _ x := ⟨m.1, t2, m.2⟩
  have b := L.aux_lem_32166 m.1
  refine ⟨_, inv_mem u, (aux_sym_3653 γ x).symm ▸ ms D R sd.1 sd.2.1 _ x _ a ?_ (Submodule.span_mono (forall_mem_image.2 fun y j =>
    ⟨Submodule.subset_span ⟨y, j, rfl⟩, y, rfl, fun i => by exact_mod_cast t1 y j i⟩))⟩
  rw [← (al D M _ θ 𝒯 l.1 l.2.1 B _ x (L.aux_lem_4423 a)).2, AuxStruct54.sd, ← (al D M _ θ 𝒯 l.1 l.2.1 B _ x (L.aux_lem_4423 b)).2, ← (aux_lem_13982 a).2,
    ← (aux_lem_13982 b).2]
  exact (n1 _ _ _ (aux_sym_6806 _ _ _ θ 𝒯 B.model).1).2.2.2.1 _ _ (s.2 ⟨⟨_, b.2.1, ⟨x, b.1, b.2.2⟩, rfl⟩,
    i _ (aux_lem_19605 le_rfl _) ⟨γ, u, x, ⟨b.1, b.2.2⟩, rfl⟩⟩)
theorem aux_eq_lem_11999 (f : Fin D.n → Fin E.n) (aux_sym_1028 : ∀ x y, (fun a => (ad E.L ℚ x *ᵥ y) (f a)) = ad D.L ℚ (fun a => x (f a)) *ᵥ fun a => y (f a))
    (m : ∀ z ∈ E.X, (fun a => z (f a)) ∈ D.X) (b : aux_sym_6058 R) : ∃ α, AuxNs4330 R α ∧ aux_sym_3340 E D α 0 ∧ ∀ z, aux_sym_4062 α *ᵥ z + 0 = fun a => z (f a) := by
  have k : ∀ z : aux_sym_3583 E.n ℚ, (of fun a k => if f a = k then 1 else 0) *ᵥ z = fun a => z (f a) := fun z => funext fun a => by
    simp [mulVec, dotProduct]
  have k' : ∀ z, aux_sym_4062 (of fun a k => if f a = k then 1 else 0) *ᵥ z + 0 = fun a => z (f a) := fun z => funext fun a => by
    simp [aux_sym_4062, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  refine ⟨_, fun a k => aux_lem_1807 b (by simp only [of_apply]; split_ifs <;> simp), ⟨fun x => ext_iff_mulVec.2 fun y => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, k, k, k, aux_sym_1028], ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩,
    fun z u => k' z ▸ m z u⟩, k'⟩
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨(aux_sym_122.aux_lem_18342 (aux_sym_363 D)).2.1, zero_mem _⟩ : D.aux_decl_364 0 ≤ ⊥) u), mulVec_zero]
theorem aux_exists_lem_74 (h : aux_sym_2788 D R) : ∃ (E : AuxStruct54) (e : Fin D.n ⊕ Fin D.n ≃ Fin E.n), auxDef_688 e ∧ aux_sym_2788 E (R + R) := by
  have a := aux_lem_30134 h (le_self_add (b := R))
  refine ⟨aux_sym_4804.aux_sym_2382 D D, aux_sym_4804.aux_sym_2758 _ _, ⟨fun _ _ x x' => aux_sym_4804.aux_eq_lem_1883 x x', aux_sym_4804.aux_iff_lem_1557, rfl⟩, a.1, ⟨add_le_add h.2.1.1 h.2.1.1, fun i j k => ?_⟩,
    fun ⟨i, _⟩ => ?_⟩ <;> obtain ⟨i, rfl⟩ := (aux_sym_4804.aux_sym_2758 D.n D.n).surjective i
  · obtain ⟨j, rfl⟩ := (aux_sym_4804.aux_sym_2758 D.n D.n).surjective j
    obtain ⟨k, rfl⟩ := (aux_sym_4804.aux_sym_2758 D.n D.n).surjective k
    have z : |(0 : ℤ)| ≤ (R + R : ℕ) := Int.natCast_nonneg _
    change |aux_sym_4804.aux_sym_5035 (α := aux_sym_5046 (D.n + D.n) ℤ) _ _ _ _ _| ≤ _
    rw [aux_sym_4804.aux_eq_lem_15578]
    rcases i with i | i <;> refine (congrArg abs (aux_sym_4804.aux_sym_10721 _ j k)).trans_le ?_ <;> rcases j with j | j <;> rcases k with k | k <;>
      first | exact z | exact a.2.1.2 i j k
  · change aux_sym_1701 _ (aux_sym_4804.aux_sym_5035 _ _ (aux_sym_4804.aux_sym_2758 D.n D.n i))
    rw [aux_sym_4804.aux_eq_lem_15578]
    rcases i with i | i <;> exact a.2.2 (i, ())
theorem den (lv : F.aux_sym_3085) (aux_sym_6849 : F.aux_sym_11004) (aux_sym_4045 : auxDef_6583) {e : Fin D.n ⊕ Fin D.n ≃ Fin E.n} (h : auxDef_688 e) (sd : aux_sym_2788 E R) {x} {φ : aux_sym_5046 D.n ℚ}
    (p : ∀ a ∈ D.aux_decl_364 x, ∀ b ∈ D.aux_decl_364 x, φ *ᵥ (ad D.L ℚ a *ᵥ b) = ad D.L ℚ (φ *ᵥ a) *ᵥ (φ *ᵥ b)) (z : aux_sym_5035 e x (aux_sym_4062 φ *ᵥ x) ∈ E.X) {α β Y}
    (g : aux_sym_352 e α β ∈ E.aux_sym_5807 M) (t : AuxNs4273 (E.aux_decl_364 (aux_sym_47 (aux_sym_352 e α β) (aux_sym_5035 e x (aux_sym_4062 φ *ᵥ x)))) Y) :
    ∃ N : ℕ, 0 < N ∧ N ≤ (Y + 2) ^ A 9 R ∧ ∀ a, aux_sym_7755 a ∈ D.aux_decl_364 x → ∃ b, (N : ℚ) • φ *ᵥ aux_sym_7755 a = aux_sym_7755 b := by
  have i := L.aux_lem_32166 ((aux_iff_lem_1557 h _ _).1 z).1
  have q : ∀ ψ : ℝ →ₗ[ℚ] ℚ, aux_sym_5035 e (ψ ∘ x) (φ *ᵥ (ψ ∘ x)) = ψ ∘ aux_sym_5035 e x (aux_sym_4062 φ *ᵥ x) := fun ψ =>
    (congrArg (aux_sym_5035 e _) (L.eq_of_matrix_linear_map_lem_13 ψ φ x).symm).trans (aux_eq_lem_10637 x _ ψ).symm
  have r := fun a w a' w' => (congrArg (aux_sym_5035 e (ad D.L ℚ a *ᵥ a')) (p a w a' w')).trans (aux_eq_lem_15649 h _ _ _ _).symm
  rw [← aux_sym_122.aux_eq_lem_9447, (aux_sym_6849 E E _ _ _ ((lv E 1).2 _ (aux_decl_416 lv g)) (aux_sym_122.aux_lem_18342 z)).2.2.2.1] at t
  have aux_sym_5336 : E.aux_decl_364 (aux_sym_5035 e x (aux_sym_4062 φ *ᵥ x)) ≤ (D.aux_decl_364 x).map ((linearMapDef_122 ℚ e).comp (LinearMap.id.prod φ.mulVecLin)) := sInf_le ⟨by
    rintro _ ⟨a, w, rfl⟩ _ ⟨a', w', rfl⟩
    exact ⟨_, i.2.1 a w a' w', r a w a' w'⟩, L.aux_lem_33201.2 fun ψ => ⟨_, L.aux_lem_33201.1 i.2.2 ψ, q ψ⟩⟩
  have aux_sym_5270 : D.aux_decl_364 x ≤ D.aux_decl_364 x ⊓ (E.aux_decl_364 (aux_sym_5035 e x (aux_sym_4062 φ *ᵥ x))).comap ((linearMapDef_122 ℚ e).comp (LinearMap.id.prod φ.mulVecLin)) := sInf_le
    ⟨fun a w a' w' => ⟨i.2.1 a w.1 a' w'.1, (congrArg (· ∈ E.aux_decl_364 _) (r a w.1 a' w'.1)).mpr ((L.aux_lem_32166 z).2.1 _ w.2 _ w'.2)⟩,
      L.aux_lem_33201.2 fun ψ => ⟨L.aux_lem_33201.1 i.2.2 ψ, (congrArg (· ∈ E.aux_decl_364 _) (q ψ)).mpr (L.aux_lem_33201.1 (L.aux_lem_32166 z).2.2 ψ)⟩⟩
  have aux_sym_5555 : ∀ a b, aux_sym_5088 (aux_sym_352 e α β) *ᵥ aux_sym_5035 e a b = aux_sym_5035 e (aux_sym_5088 α *ᵥ a) (aux_sym_5088 β *ᵥ b) := fun a b => by rw [aux_sym_5088, aux_lem_32126, aux_eq_lem_2886]; rfl
  have aux_sym_3657 : ∀ (γ : aux_sym_5527 D.n) a, aux_sym_5088 γ⁻¹ *ᵥ aux_sym_5088 γ *ᵥ a = a := fun γ a => by
    rw [mulVec_mulVec, show aux_sym_5088 γ⁻¹ * aux_sym_5088 γ = 1 from (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans (by
      rw [Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]), one_mulVec]
  obtain ⟨N, n0, n1, aux_sym_6544⟩ := aux_sym_4045 D D E e h R sd.1 sd.2.1.1 _ _ t fun b ⟨w, aux_sym_3055, aux_sym_2416⟩ => by
    obtain ⟨a, -, rfl⟩ := aux_sym_5336 aux_sym_3055
    obtain ⟨aux_sym_2778, y2⟩ := (aux_iff_lem_1301 _ _ _ _).1 ((aux_sym_5555 a (φ *ᵥ a)).symm.trans aux_sym_2416)
    rw [← y2, ← aux_sym_3657 α a, aux_sym_2778, mulVec_zero, mulVec_zero, mulVec_zero]
  refine ⟨N, n0, n1, fun a w => ?_⟩
  obtain ⟨f, h_step_28263⟩ := aux_sym_6544 (α.1 *ᵥ a) (aux_sym_5088 β *ᵥ φ *ᵥ aux_sym_7755 a) ⟨_, (aux_sym_5270 w).2, (aux_sym_5555 (aux_sym_7755 a) _).trans (congrArg (aux_sym_5035 e · _) (aux_sym_122.aux_eq_lem_11509 _ a).symm)⟩
  exact ⟨β⁻¹.1 *ᵥ f, by rw [aux_sym_122.aux_eq_lem_11509, ← h_step_28263, mulVec_smul]; exact congrArg _ (aux_sym_3657 β _).symm⟩

end aux_sym_4729.G
