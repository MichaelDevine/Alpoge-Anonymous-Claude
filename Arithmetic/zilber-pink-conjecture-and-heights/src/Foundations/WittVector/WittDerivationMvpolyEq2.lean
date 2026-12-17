module
public import Foundations.WittVector.WittMvpolyPolyEq6
public import Foundations.Derivation.DerivationMvpolyPolyMem2
public import Foundations.WittVector.WittMvpolyPolyEq5

@[expose] public section

noncomputable section
namespace aux_sym_6310
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k]

namespace AuxNs4660

theorem witt_eq_of_ring_hom_lem_9 {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (f : B →+* C) (g : A →+* B)
    (x : WittVector p A) : WittVector.map f (WittVector.map g x) = WittVector.map (f.comp g) x := by
  ext j; simp [WittVector.map_coeff]
theorem witt_eq_of_ring_hom_lem_10 {A : Type*} [CommRing A] (f : A →+* A) (hf : ∀ x, f x = x) (x : WittVector p A) :
    WittVector.map f x = x := by
  ext j; simp [WittVector.map_coeff, hf]
theorem coeff_eq_of_mvpoly_lem_50 (i : Fin n) (P : MvPolynomial (V n) k) : (shift p k i P).coeff 0 = P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    show ((shift p k i) (algebraMap k _ c)).coeff 0 = algebraMap k _ c
    rw [AlgHom.commutes, Polynomial.algebraMap_apply, Polynomial.coeff_C_zero]
  | add P Q hP hQ => rw [map_add, Polynomial.coeff_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, Polynomial.mul_coeff_zero, hP]
    congr 1
    rw [show shift p k i (X v) = _ from aux_lem_23598 _ v]
    split_ifs
    · rw [Polynomial.coeff_zero_eq_eval_zero, WittMvpolyNs18.witt_poly_eq_lem_2]; simp [aux_sym_3790]
    · simp [aux_sym_3790, WittVector.map_coeff]
end AuxNs4660

theorem eq_of_witt_mvpoly_lem_7 (z : Fin n → WittVector p k) (P : MvPolynomial (V n) k) :
    constantCoeff (trans z P) = ev k z P := by
  have hu : ∀ i, WittVector.map (constantCoeff : MvPolynomial (V n) k →+* k)
      (aux_sym_3790 p k i) = 0 := by
    intro i; ext j; simp [aux_sym_3790, WittVector.map_coeff]
  have hc : ∀ i, WittVector.map (constantCoeff : MvPolynomial (V n) k →+* k)
      (aux_sym_2745 p k (MvPolynomial (V n) k) (z i)) = z i := by
    intro i
    rw [aux_sym_6310.aux_sym_2745, AuxNs4660.witt_eq_of_ring_hom_lem_9]
    exact AuxNs4660.witt_eq_of_ring_hom_lem_10 _ (fun x => by simp) _
  have key : (constantCoeff : MvPolynomial (V n) k →+* k).comp
      (trans z : MvPolynomial (V n) k →+* MvPolynomial (V n) k) =
      (ev k z : MvPolynomial (V n) k →+* k) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      show constantCoeff (trans z (C c)) = ev k z (C c)
      simp [MvPolynomial.algHom_C]
    · intro v
      show constantCoeff (trans z (X v)) = ev k z (X v)
      simp only [aux_sym_6310.trans, aux_lem_23598]
      rw [← WittVector.map_coeff (constantCoeff : MvPolynomial (V n) k →+* k), map_add, hu, hc,
        add_zero]
  exact DFunLike.congr_fun key P
theorem of_witt_lem_57 (z : Fin n → WittVector p k) : AuxNs3561 (fun i => shift p k i) (trans z) := by
  intro i P a
  show trans z ((shift p k i P).coeff a) = (shift p k i (trans z P)).coeff a
  have aux_sym_2202 : ∀ i', WittVector.map
      ((Polynomial.mapAlgHom (trans z) :
          (MvPolynomial (V n) k)[X] →ₐ[k] (MvPolynomial (V n) k)[X]) :
        (MvPolynomial (V n) k)[X] →+* (MvPolynomial (V n) k)[X])
      (WittVector.map Polynomial.C (aux_sym_3790 p k i') +
        if i' = i then WittVector.teichmuller p Polynomial.X else 0) =
      WittVector.map (shift p k i : MvPolynomial (V n) k →+* (MvPolynomial (V n) k)[X])
        (aux_sym_2745 p k _ (z i') + aux_sym_3790 p k i') := by
    intro i'
    have h1 : ((Polynomial.mapAlgHom (trans z) : (MvPolynomial (V n) k)[X] →ₐ[k]
        (MvPolynomial (V n) k)[X]) : (MvPolynomial (V n) k)[X] →+* (MvPolynomial (V n) k)[X]).comp
        Polynomial.C =
        Polynomial.C.comp (trans z : MvPolynomial (V n) k →+* MvPolynomial (V n) k) :=
      RingHom.ext fun x => by simp [Polynomial.coe_mapAlgHom]
    have h2 : (Polynomial.C : MvPolynomial (V n) k →+* (MvPolynomial (V n) k)[X]).comp
        (algebraMap k (MvPolynomial (V n) k)) = algebraMap k (MvPolynomial (V n) k)[X] :=
      RingHom.ext fun c => (Polynomial.algebraMap_apply c).symm
    have hT : WittVector.map (trans z : MvPolynomial (V n) k →+* MvPolynomial (V n) k)
        (aux_sym_3790 p k i') = aux_sym_2745 p k _ (z i') + aux_sym_3790 p k i' := witt_lem_55 _ i'
    have hS : WittVector.map (shift p k i : MvPolynomial (V n) k →+* (MvPolynomial (V n) k)[X])
        (aux_sym_3790 p k i') = WittVector.map Polynomial.C (aux_sym_3790 p k i') +
          (if i' = i then WittVector.teichmuller p Polynomial.X else 0) := witt_lem_55 _ i'
    have hd : WittVector.map ((Polynomial.mapAlgHom (trans z) : (MvPolynomial (V n) k)[X] →ₐ[k]
        (MvPolynomial (V n) k)[X]) : (MvPolynomial (V n) k)[X] →+* (MvPolynomial (V n) k)[X])
        (if i' = i then WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])
          else 0) =
        if i' = i then WittVector.teichmuller p Polynomial.X else 0 := by
      split_ifs
      · rw [WittVector.map_teichmuller]; simp [Polynomial.coe_mapAlgHom]
      · exact map_zero _
    rw [map_add, map_add, witt_ring_hom_eq_of_alg_hom_lem, hS, hd, AuxNs4660.witt_eq_of_ring_hom_lem_9, h1, ← AuxNs4660.witt_eq_of_ring_hom_lem_9, hT, map_add,
      aux_sym_6310.aux_sym_2745, aux_sym_6310.aux_sym_2745, AuxNs4660.witt_eq_of_ring_hom_lem_9, h2, add_assoc]
  have key : Polynomial.mapAlgHom (trans z) (shift p k i P) = shift p k i (trans z P) := by
    unfold aux_sym_6310.shift aux_sym_6310.trans
    rw [aux_eq_lem_16167, aux_eq_lem_16167]
    exact congrArg (fun Z => ev k Z P) (funext aux_sym_2202)
  rw [← key, Polynomial.coe_mapAlgHom, Polynomial.coeff_map]
  rfl
theorem of_witt_lem_56 (z : Fin n → WittVector p k) : AuxNs2322 auxDef_2928 (trans z) := by
  rintro ⟨i, j⟩
  have hc : ∀ l, (aux_sym_2745 p k (MvPolynomial (V n) k) (z i)).coeff l ∈
      supported k {u : V n | auxDef_2928 u < auxDef_2928 (i, j)} := by
    intro l; rw [aux_sym_6310.aux_sym_2745, WittVector.map_coeff]; exact Subalgebra.algebraMap_mem _ _
  have hu : ∀ l < j, (aux_sym_3790 p k i).coeff l ∈ supported k {u : V n | auxDef_2928 u < auxDef_2928 (i, j)} := by
    intro l hl
    simp only [aux_sym_3790, WittVector.coeff_mk]
    apply X_mem_supported.2
    show auxDef_2928 (i, l) < auxDef_2928 (i, j)
    have := i.pos
    simp only [auxDef_2928]; nlinarith
  have key := aux_mem_lem_1764 (supported k {u : V n | auxDef_2928 u < auxDef_2928 (i, j)}).toSubring j
    (fun l _ => hc l) hu
  have h := add_mem key (hc j)
  rw [sub_right_comm, sub_add_cancel] at h
  simpa [aux_sym_6310.trans, aux_lem_23598, aux_sym_3790] using h
namespace AuxNs4660

theorem aux_eq_lem_2573 (i : Fin n) (v : V n) : shift p k i (X v) =
    (WittVector.map Polynomial.C (aux_sym_3790 p k v.1) +
      if v.1 = i then WittVector.teichmuller p Polynomial.X else 0).coeff v.2 := by
  exact aux_lem_23598 _ v
theorem witt_poly_eq_lem_5 (i : Fin n) (j : ℕ) :
    (WittVector.map Polynomial.C (aux_sym_3790 p k i)).coeff j = Polynomial.C (X (i, j)) := by
  simp [aux_sym_3790, WittVector.map_coeff]
theorem witt_mvpoly_mem_lem_2 (s : Set (V n)) (l a : ℕ) :
    ((WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])).coeff l).coeff a ∈
      supported k s := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [WittVector.teichmuller_coeff_zero, Polynomial.coeff_X]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hl]; simp
private theorem aux_sym_263 {s : Set (V n)} {f : (MvPolynomial (V n) k)[X]} :
    f ∈ (Polynomial.mapRingHom (supported k s).toSubring.subtype).range ↔
      ∀ a, f.coeff a ∈ supported k s := by
  constructor
  · rintro ⟨g, rfl⟩ a
    rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    exact (g.coeff a).2
  · intro h
    obtain ⟨g, hg⟩ := (Polynomial.lifts_iff_coeff_lifts (f := (supported k s).toSubring.subtype)
      f).2 fun a => ⟨⟨_, h a⟩, rfl⟩
    exact ⟨g, hg⟩
theorem aux_decl_429 (i : Fin n) (v : V n) (a : ℕ) :
    (shift p k i (X v)).coeff a ∈ supported k {u | auxDef_2928 u ≤ auxDef_2928 v} := by
  have hx : ∀ l ≤ v.2, (WittVector.map Polynomial.C (aux_sym_3790 p k v.1)).coeff l ∈
      (Polynomial.mapRingHom (supported k {u : V n | auxDef_2928 u ≤ auxDef_2928 v}).toSubring.subtype).range := by
    intro l hl
    rw [aux_sym_263, witt_poly_eq_lem_5]
    intro b
    rw [Polynomial.coeff_C]
    split_ifs
    · apply X_mem_supported.2
      show auxDef_2928 (v.1, l) ≤ auxDef_2928 v
      simp only [auxDef_2928]; gcongr
    · exact zero_mem _
  have hy : ∀ l, (if v.1 = i then
      WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X]) else 0).coeff l ∈
      (Polynomial.mapRingHom (supported k {u : V n | auxDef_2928 u ≤ auxDef_2928 v}).toSubring.subtype).range := by
    intro l; rw [aux_sym_263]; intro b
    split_ifs
    · exact witt_mvpoly_mem_lem_2 _ l b
    · simp
  have h := add_mem (aux_mem_lem_1764 _ v.2 (fun l hl => hx l hl.le) (fun l _ => hy l))
    (add_mem (hx v.2 le_rfl) (hy v.2))
  rw [sub_sub, sub_add_cancel] at h
  rw [aux_eq_lem_2573]
  exact aux_sym_263.1 h a
end AuxNs4660

namespace AuxNs4660

def mvpolyPolyFinsetDef (σ : Type*) (w : σ → ℕ) : aux_sym_6440 (MvPolynomial σ k)[X] where
  F x := { carrier := {G | ∀ a, ∀ c ∈ (G.coeff a).support, ((Finsupp.weight w c + a : ℕ) : ℤ) = x}
           zero_mem' := fun a c hc => by simp at hc
           add_mem' := fun {G H} hG hH a c hc => by
             classical
             rw [Polynomial.coeff_add] at hc
             rcases Finset.mem_union.mp (support_add hc) with h | h
             exacts [hG a c h, hH a c h]
           neg_mem' := fun {G} hG a c hc => hG a c (by simpa using hc) }
  one := by
    intro a c hc
    rw [Polynomial.coeff_one] at hc
    split_ifs at hc with h
    · subst h; rw [← C_1] at hc; rw [MvpolyPolyNs22.eq_zero_of_mvpoly_lem_23 hc]; simp
    · simp at hc
  mul := by
    intro x y G H hG hH a c hc
    classical
    rw [Polynomial.coeff_mul] at hc
    obtain ⟨⟨b, d⟩, aux_sym_7917, hc'⟩ := Finset.mem_biUnion.mp (support_sum hc)
    obtain ⟨c1, h1, c2, h2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hc')
    have hbd' : b + d = a := by simpa using aux_sym_7917
    have e1 := hG b c1 h1
    have e2 := hH d c2 h2
    rw [← e1, ← e2, map_add, ← hbd']; push_cast; ring

theorem coeff_finsupp_iff_of_mvpoly_lem_2 {σ : Type*} {w : σ → ℕ} {x : ℤ} {G : (MvPolynomial σ k)[X]} :
    G ∈ (mvpolyPolyFinsetDef σ w).F x ↔ ∀ a, ∀ c ∈ (G.coeff a).support, ((Finsupp.weight w c + a : ℕ) : ℤ) = x :=
  Iff.rfl
theorem hom (i : Fin n) (v : V n) (a : ℕ) :
    ∀ c ∈ ((shift p k i (X v)).coeff a).support, Finsupp.weight (auxDef_11020 p) c + a = auxDef_11020 p v := by
  intro c hc
  have hW : aux_sym_3264 (mvpolyPolyFinsetDef (k := k) (V n) (auxDef_11020 p)) 1 v.2
      (WittVector.map Polynomial.C (aux_sym_3790 p k v.1) +
        if v.1 = i then WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])
        else 0) := by
    refine aux_sym_3264.add ?_ ?_
    · intro j _
      rw [witt_poly_eq_lem_5, coeff_finsupp_iff_of_mvpoly_lem_2]
      intro b c' hc'
      rw [Polynomial.coeff_C] at hc'
      split_ifs at hc' with hb
      · rw [MvpolyPolyNs22.finsupp_eq_of_mvpoly_lem_2 hc', MvpolyPolyNs22.finsupp_eq_lem_10, hb]; simp [auxDef_11020]
      · simp at hc'
    · split_ifs
      · refine aux_sym_3264.aux_sym_8355 ?_
        rw [coeff_finsupp_iff_of_mvpoly_lem_2]; intro b c' hc'
        rw [Polynomial.coeff_X] at hc'
        split_ifs at hc' with hb
        · rw [← C_1] at hc'; rw [MvpolyPolyNs22.eq_zero_of_mvpoly_lem_23 hc', ← hb]; simp
        · simp at hc'
      · exact aux_sym_3264.aux_sym_256
  have h := coeff_finsupp_iff_of_mvpoly_lem_2.1 (hW v.2 le_rfl) a c (by rw [aux_eq_lem_2573] at hc; exact hc)
  have h' : ((Finsupp.weight (auxDef_11020 p) c + a : ℕ) : ℤ) = ((auxDef_11020 p v : ℕ) : ℤ) := by
    rw [h]; simp [auxDef_11020]
  exact_mod_cast h'
def aux_sym_1508 (i : Fin n) : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k) where
  toFun P := (shift p k i P).coeff 1
  map_add' P Q := by simp
  map_smul' c P := by simp
  map_one_eq_zero' := by simp [Polynomial.coeff_one]
  leibniz' P Q := by
    show (shift p k i (P * Q)).coeff 1 = P • (shift p k i Q).coeff 1 + Q • (shift p k i P).coeff 1
    rw [map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [coeff_eq_of_mvpoly_lem_50, smul_eq_mul]
    ring

theorem eq_of_mvpoly_lem_211 (i : Fin n) (P : MvPolynomial (V n) k) :
    aux_sym_1508 (p := p) i P = (shift p k i P).coeff 1 := rfl
end AuxNs4660

theorem aux_lem_11559 [CharP k p] [PerfectRing k p] :
    AuxNs4561 (auxDef_11020 p) (auxDef_2928 (n := n)) (fun i => shift p k i) := by
  refine ⟨fun v => pow_pos (Fact.out : Nat.Prime p).pos _, ?_,
    AuxNs4660.coeff_eq_of_mvpoly_lem_50,
    AuxNs4660.hom, AuxNs4660.aux_decl_429, ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [auxDef_2928] at h
    have ha := a.isLt
    have hc := c.isLt
    have aux_sym_7917 : b = d := by
      rcases lt_trichotomy b d with aux_sym_7917 | aux_sym_7917 | aux_sym_7917
      · exfalso; have : (b + 1) * n ≤ d * n := Nat.mul_le_mul_right _ aux_sym_7917; nlinarith
      · exact aux_sym_7917
      · exfalso; have : (d + 1) * n ≤ b * n := Nat.mul_le_mul_right _ aux_sym_7917; nlinarith
    subst aux_sym_7917
    exact Prod.ext (Fin.ext (Nat.add_left_cancel h)) rfl
  · intro F hF
    by_contra aux_sym_3246
    push_neg at aux_sym_3246
    refine of_mvpoly_lem_170 (p := p) (fun v => ?_) hF
    refine mvpoly_eq_zero_of_derivation_finset_lem v.1 (AuxNs4660.aux_sym_1508 (p := p) v.1) ?_ ?_ ?_
      (by rw [AuxNs4660.eq_of_mvpoly_lem_211]; exact aux_sym_3246 v.1) v.2
    · intro u hu
      simp [AuxNs4660.eq_of_mvpoly_lem_211, AuxNs4660.aux_eq_lem_2573, hu, AuxNs4660.witt_poly_eq_lem_5]
    · simp [AuxNs4660.eq_of_mvpoly_lem_211, AuxNs4660.aux_eq_lem_2573, AuxNs4660.witt_poly_eq_lem_5,
        WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero]
    · intro j hj
      have := witt_poly_eq_zero_lem_3 (p := p) (aux_sym_3790 p k v.1) j hj
      simpa [AuxNs4660.eq_of_mvpoly_lem_211, AuxNs4660.aux_eq_lem_2573, aux_sym_3790] using this
end aux_sym_6310
