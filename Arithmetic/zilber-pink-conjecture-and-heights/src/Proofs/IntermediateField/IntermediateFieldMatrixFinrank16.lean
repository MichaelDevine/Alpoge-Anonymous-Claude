import Proofs.Scheme.SchemeIntermediateFieldMatrix
import Proofs.Matrix.MatrixSubmoduleLinearMapIff16
import Proofs.Matrix.MatrixRingHomSubgroup5

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.F.AuxNs1994
open aux_sym_6671 aux_sym_6671.L aux_sym_6671.AuxStruct54 Matrix Module IntermediateField
open aux_sym_9078 (aux_sym_5591)
open aux_sym_2902.aux_sym_6501 (aux_lem_26092)

theorem aux_lem_5077 {D : AuxStruct54} {P s : aux_sym_5527 D.n} {c : ℝ} {y} (a : auxDef_4889 D.L D.y₀ s) (h : D.aux_sym_22 P c y) : D.aux_sym_22 (s * P) c (aux_sym_47 s y) := by
  have e : (aux_sym_7426 ℝ s)ᵀ * D.aux_sym_6532 (aux_sym_47 s y) * aux_sym_7426 ℝ s = D.aux_sym_6532 y := by
    have : ad D.L ℝ (aux_sym_47 s y) * aux_sym_7426 ℝ s = aux_sym_7426 ℝ s * ad D.L ℝ y := (aux_eq_lem_13218 a y).symm
    rw [aux_sym_6532, aux_sym_6532, mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (aux_sym_7426 ℝ s), add_mul, smul_mul_assoc, sq, mul_assoc (ad _ _ _), this,
      ← mul_assoc (ad _ _ _), this, mul_assoc (aux_sym_7426 ℝ s), ← mul_smul_comm, one_mul, ← mul_one_add, ← mul_assoc, aux_eq_lem_15457 a, sq]
  refine ⟨a.2.le ⟨y, h.1, rfl⟩, h.2.imp fun χ k => ?_⟩
  rw [← e] at k
  change aux_sym_9078.aux_sym_7418 c ((aux_sym_7426 ℝ (s * P))ᵀ * _ * aux_sym_7426 ℝ (s * P)) χ
  rw [aux_eq_lem_4990, transpose_mul]
  simpa only [mul_assoc] using k
open Classical in
theorem finset_lem_10 (lv : aux_sym_6671.F.aux_sym_3085) {D : AuxStruct54} {M M' : ℕ} {PP T : Finset (aux_sym_5527 D.n)} {c : ℝ} (h : auxDef_12768 D M' PP c)
    (t : ∀ γ ∈ D.aux_sym_5807 M', ∃ s ∈ T, s * γ ∈ D.aux_sym_5807 M) : auxDef_12768 D M (Finset.image₂ (· * ·) T PP) c := fun y m => by
  obtain ⟨γ, a, P, b, r⟩ := h y m
  obtain ⟨s, u, v⟩ := t γ a
  have := mul_mem (aux_sym_2902.aux_sym_10111 (one_dvd _) v) (inv_mem (aux_sym_2902.aux_sym_10111 (one_dvd _) a))
  rw [mul_inv_cancel_right] at this
  exact ⟨_, v, _, Finset.mem_image₂_of_mem u b, aux_sym_122.aux_sym_10662 s γ y ▸ aux_lem_5077 (((lv D 1).1 s).1 this).1 r⟩
theorem aux_sym_6089 (lv : aux_sym_6671.F.aux_sym_3085) (red : auxDef_12687) (idx : AuxStruct23.auxDef_13616) : auxDef_13711 := fun D M M0 => by
  classical
  obtain ⟨c, PP, c0, h⟩ := red D
  have := ((idx D).1 M M0).2
  have := Fintype.ofFinite (D.aux_sym_5807 1 ⧸ (D.aux_sym_5807 M).subgroupOf (D.aux_sym_5807 1))
  exact ⟨c, _, c0, finset_lem_10 lv (T := Finset.univ.image fun q : D.aux_sym_5807 1 ⧸ (D.aux_sym_5807 M).subgroupOf (D.aux_sym_5807 1) => q.out⁻¹.1) h fun γ a =>
    let δ : D.aux_sym_5807 1 := ⟨γ, aux_sym_2902.aux_sym_10111 (one_dvd _) a⟩
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk δ)),
      (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := (D.aux_sym_5807 M).subgroupOf (D.aux_sym_5807 1)) δ))) :)⟩⟩

theorem aux_iff_lem_1498 {κ : Type} {d : ℕ} {x : κ → ℂ} : aux_sym_9078.F.AuxNs823 ⊥ d x ↔
    ∃ k : IntermediateField ℚ ℂ, FiniteDimensional ℚ k ∧ finrank ℚ k ≤ d ∧ ∀ i j, x i / x j ∈ k := by
  have e : ∀ (F : Subfield ℂ) a b, finrank ℚ (F.toIntermediateField (K := ℚ) a) =
      finrank (⊥ : Subfield ℂ) (F.toIntermediateField (K := (⊥ : Subfield ℂ)) b) := fun F a b => Algebra.finrank_eq_of_equiv_equiv
    (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
      obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
  constructor
  · rintro ⟨L, f, l, h⟩
    have : _ = finrank (⊥ : Subfield ℂ) L := e L.toSubfield (fun q => SubfieldClass.ratCast_mem _ q) L.algebraMap_mem
    exact ⟨_, Module.finite_of_finrank_pos (this ▸ Module.finrank_pos), this.trans_le l, fun i j => h j i⟩
  · rintro ⟨k, f, l, h⟩
    have : finrank ℚ k = _ := e k.toSubfield k.algebraMap_mem fun x => (bot_le (a := k.toSubfield)) x.2
    exact ⟨_, Module.finite_of_finrank_pos (this ▸ Module.finrank_pos), this.symm.trans_le l, fun i j => h j i⟩

theorem finrank_lem_7 (f1 : aux_sym_2859.aux_sym_5369) {D : AuxStruct54} (C : D.AuxNs171) {M d : ℕ} (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) {p} (m : p ∈ D.X) (h : aux_sym_9078.F.AuxNs823 ⊥ d (C.θ M p)) :
    aux_sym_9078.F.AuxNs823 ⊥ (finrank ℚ ℚ⟮C.ζ M⟯ * finrank ℚ ℚ⟮C.ζ 3⟯ * d) (C.θ 3 p) := by
  obtain ⟨k, f, l, h⟩ := aux_iff_lem_1498.1 h
  obtain ⟨B, z⟩ := C.base M M0 aux_sym_7414
  obtain ⟨B', z'⟩ := C.base 3 three_pos dvd_rfl
  have := adjoin.finiteDimensional z.isIntegral
  have := adjoin.finiteDimensional z'.isIntegral
  obtain ⟨k', f', -, l', h'⟩ := f1 (ℚ⟮C.ζ M⟯ ⊔ ℚ⟮C.ζ 3⟯ ⊔ k) _ (fun i : _ × _ => C.θ 3 p i.1 / C.θ 3 p i.2) {_} fun σ s => by
    obtain ⟨e1, e2⟩ := C.ex M σ M0 aux_sym_7414 (s _ (SetLike.le_def.1 (le_sup_of_le_left le_sup_left) (mem_adjoin_simple_self _ _)))
    obtain ⟨y, u, a, b⟩ := e1 p m
    obtain ⟨-, m', t, t0, e⟩ := e2 p y u a b
    obtain ⟨j, aux_sym_3336⟩ := Function.ne_iff.1 (B.model.ne p m)
    replace aux_sym_3336 : C.θ M p j ≠ 0 := aux_sym_3336
    obtain ⟨γ, g, e'⟩ := (B.sep p m y m').1 ⟨t * (σ (C.θ M p j) / C.θ M p j), mul_ne_zero t0 (div_ne_zero (σ.map_ne_zero_iff.2 aux_sym_3336) aux_sym_3336),
      e.trans (funext fun i => by
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc, div_mul_comm, ← s _ (le_sup_right (b := k) (h i j)),
          ← map_mul, div_mul_cancel₀ _ aux_sym_3336])⟩
    exact Finset.mem_singleton.2 (funext fun i => (map_div₀ σ _ _).trans ((aux_lem_26092 ((C.ex 3 σ three_pos dvd_rfl (s _ (SetLike.le_def.1
      (le_sup_of_le_left le_sup_right) (mem_adjoin_simple_self _ _)))).2 p y u a (C.wf _ _ _ _ a).2.2.1).2.2 i.1 i.2).symm.trans
        (aux_lem_26092 ((B'.sep p m y m').2 ⟨γ, aux_sym_2902.aux_sym_10111 aux_sym_7414 g, e'⟩) i.1 i.2)))
  exact aux_iff_lem_1498.2 ⟨k', f', (l'.trans_eq (mul_one _)).trans ((finrank_sup_le _ _).trans (Nat.mul_le_mul (finrank_sup_le _ _) l)),
    fun i j => h' (i, j)⟩

theorem of_finrank_lem_10 (f1 : aux_sym_2859.aux_sym_5369) (t0 : auxDef_6795) {D : AuxStruct54} (C : D.AuxNs171) {M c k e b : ℕ} (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M)
    (h : ∀ d, ∀ p ∈ D.X, aux_sym_9078.F.AuxNs823 ⊥ d (C.θ 3 p) → ∃ N ≤ c * d ^ k, D.auxDef_2384 (D.aux_sym_3023 p) N)
    (he : finrank ℚ ℚ⟮C.ζ M⟯ * finrank ℚ ℚ⟮C.ζ 3⟯ ≤ e) (hb : c * e ^ k + k ≤ b) : auxDef_4024 D M (C.θ M) b := fun d p m a => by
  obtain ⟨N, l, x⟩ := h _ p m (finrank_lem_7 f1 C M0 aux_sym_7414 m a)
  obtain ⟨L, f, d0, -⟩ := a
  refine ⟨N, l.trans ?_, (((t0 D M _ _ _ M0 aux_sym_7414 (C.base M M0 aux_sym_7414).1).2 p m).2.2 N).2
    ((((t0 D 3 _ _ _ three_pos dvd_rfl (C.base 3 three_pos dvd_rfl).1).2 p m).2.2 N).1 x)⟩
  rw [mul_pow, ← mul_assoc]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_left c (Nat.pow_le_pow_left he k)).trans (le_of_add_le_left hb))
    (Nat.pow_le_pow_right (Module.finrank_pos.trans_le d0) (le_of_add_le_right hb))
theorem aux_lem_11233 (f1 : aux_sym_2859.aux_sym_5369) (t0 : auxDef_6795) : auxDef_12833 := fun S aux_sym_822 D _ M0 aux_sym_7414 =>
  let ⟨_, _, h⟩ := aux_sym_822 D
  ⟨_, fun _ => of_finrank_lem_10 f1 t0 (S.C D) M0 aux_sym_7414 h le_rfl⟩

end aux_sym_4729.F.AuxNs1994
