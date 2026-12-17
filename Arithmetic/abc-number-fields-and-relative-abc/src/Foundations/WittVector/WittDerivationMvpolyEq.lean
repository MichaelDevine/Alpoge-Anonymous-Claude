module
public import Foundations.WittVector.WittMvpolyPolyEq3
public import Foundations.Derivation.DerivationMvpolyPolyMem
public import Foundations.WittVector.WittMvpolyPolyEq2

@[expose] public section

noncomputable section
namespace aux_sym_6310
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k]

namespace AuxNs4660

theorem witt_eq_of_ring_hom_lem_9 {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (f : B →+* C) (g : A →+* B)
    (x : WittVector p A) : WittVector.map f (WittVector.map g x) = WittVector.map (f.comp g) x := by
  ext j; simp

theorem witt_eq_of_ring_hom_lem_10 {A : Type*} [CommRing A] (f : A →+* A) (hf : ∀ x, f x = x) (x : WittVector p A) :
    WittVector.map f x = x := by
  ext j; simp [hf]

theorem coeff_eq_of_mvpoly_lem_50 (i : Fin n) (P : MvPolynomial (V n) k) : (shift p k i P).coeff 0 = P := by
  let φ : (MvPolynomial (V n) k)[X] →ₐ[k] MvPolynomial (V n) k :=
    (Polynomial.aeval (0 : MvPolynomial (V n) k)).restrictScalars k
  have h := aux_eq_lem_16167 φ (fun i' => WittVector.map Polynomial.C (aux_sym_3790 p k i') +
    if i' = i then WittVector.teichmuller p Polynomial.X else 0) P
  have e : (fun i' => WittVector.map (φ : _ →+* _) (WittVector.map Polynomial.C (aux_sym_3790 p k i') +
      if i' = i then WittVector.teichmuller p Polynomial.X else 0)) = aux_sym_3790 p k := by
    funext i'
    rw [map_add, witt_eq_of_ring_hom_lem_9, witt_eq_of_ring_hom_lem_10]
    · split_ifs <;> simp [φ, WittVector.map_teichmuller]
    · intro x; simp [φ]
  rw [e, aux_eq_lem_5603] at h
  rw [Polynomial.coeff_zero_eq_eval_zero]
  refine Eq.trans ?_ h
  simp only [φ, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval]; rfl

end AuxNs4660

theorem eq_of_witt_mvpoly_lem_7 (z : Fin n → WittVector p k) (P : MvPolynomial (V n) k) :
    constantCoeff (trans z P) = ev k z P := by
  let ψ : MvPolynomial (V n) k →ₐ[k] k := MvPolynomial.aeval (R := k) (fun _ : V n => (0 : k))
  have h := aux_eq_lem_16167 ψ (fun i => aux_sym_2745 p k _ (z i) + aux_sym_3790 p k i) P
  have e : (fun i => WittVector.map (ψ : MvPolynomial (V n) k →+* k)
      (aux_sym_2745 p k _ (z i) + aux_sym_3790 p k i)) = z := by
    funext i
    rw [map_add, witt_ring_hom_eq_of_alg_hom_lem]
    have : WittVector.map (ψ : MvPolynomial (V n) k →+* k) (aux_sym_3790 p k i) = 0 := by
      ext j; simp [aux_sym_3790, ψ]
    rw [this, add_zero]
    exact AuxNs4660.witt_eq_of_ring_hom_lem_10 _ (fun x => rfl) _
  rw [e] at h
  rw [← h, trans]
  simp [ψ]

theorem of_witt_lem_57 (z : Fin n → WittVector p k) : AuxNs3561 (fun i => shift p k i) (trans z) := by
  intro i P a
  have key : Polynomial.mapAlgHom (trans z) (shift p k i P) = shift p k i (trans z P) := by
    conv_lhs => rw [shift, aux_eq_lem_16167]
    conv_rhs => rw [trans, aux_eq_lem_16167]
    refine congrArg (fun z => ev k z P) ?_
    funext i'
    have h1 : WittVector.map ((Polynomial.mapAlgHom (trans z) : _ →ₐ[k] _) : _ →+* _)
        (WittVector.map Polynomial.C (aux_sym_3790 p k i')) =
        WittVector.map Polynomial.C (aux_sym_2745 p k _ (z i') + aux_sym_3790 p k i') := by
      rw [AuxNs4660.witt_eq_of_ring_hom_lem_9, ← witt_lem_55 (k := k) (fun i => aux_sym_2745 p k _ (z i) + aux_sym_3790 p k i) i',
        AuxNs4660.witt_eq_of_ring_hom_lem_9]
      exact congrArg (fun f => WittVector.map f _) (RingHom.ext fun x => by simp; rfl)
    have h2 : WittVector.map ((shift p k i : _ →ₐ[k] _) : _ →+* _) (aux_sym_3790 p k i') =
        WittVector.map Polynomial.C (aux_sym_3790 p k i') +
          if i' = i then WittVector.teichmuller p Polynomial.X else 0 := by
      rw [shift, witt_lem_55]
    have h3 : WittVector.map Polynomial.C (aux_sym_2745 p k (MvPolynomial (V n) k) (z i')) =
        aux_sym_2745 p k (MvPolynomial (V n) k)[X] (z i') := by
      rw [aux_sym_2745, aux_sym_2745, AuxNs4660.witt_eq_of_ring_hom_lem_9]; congr 1
    rw [map_add, map_add, h1, witt_ring_hom_eq_of_alg_hom_lem, h2, map_add, h3]
    split_ifs
    · rw [WittVector.map_teichmuller]; simp; ring
    · simp
  have := congrArg (fun G => G.coeff a) key
  simpa [Polynomial.coeff_map] using this

theorem of_witt_lem_56 (z : Fin n → WittVector p k) : AuxNs2322 auxDef_2928 (trans z) := by
  rintro ⟨i, j⟩
  let A := (supported k {u : V n | auxDef_2928 u < auxDef_2928 ((i, j) : V n)}).toSubring
  have hlt : ∀ l < j, auxDef_2928 ((i, l) : V n) < auxDef_2928 ((i, j) : V n) := by
    intro l hl; have := i.isLt; simp only [auxDef_2928]; nlinarith
  have hc : ∀ l, (aux_sym_2745 p k (MvPolynomial (V n) k) (z i)).coeff l ∈ A := fun l => by
    simp only [aux_sym_2745, WittVector.map_coeff]; exact Subalgebra.algebraMap_mem _ _
  have hu : ∀ l < j, (aux_sym_3790 p k i).coeff l ∈ A := fun l hl => by
    simp only [aux_sym_3790, WittVector.coeff_mk]; exact (X_mem_supported).2 (hlt l hl)
  have h_step_6688 := aux_mem_lem_1764 A j (fun l _ => hc l) hu
  have e : trans z (X ((i, j) : V n)) = (aux_sym_2745 p k _ (z i) + aux_sym_3790 p k i).coeff j := by
    simp [trans, aux_lem_23598]
  rw [e]
  have hX : (aux_sym_3790 p k i).coeff j = X (i, j) := by simp [aux_sym_3790]
  have e2 : (aux_sym_2745 p k _ (z i) + aux_sym_3790 p k i).coeff j - X (i, j) =
      ((aux_sym_2745 p k _ (z i) + aux_sym_3790 p k i).coeff j - (aux_sym_2745 p k _ (z i)).coeff j - (aux_sym_3790 p k i).coeff j) +
        (aux_sym_2745 p k _ (z i)).coeff j := by rw [hX]; ring
  rw [e2]; exact A.add_mem h_step_6688 (hc j)

namespace AuxNs4660

theorem aux_eq_lem_2573 (i : Fin n) (v : V n) : shift p k i (X v) =
    (WittVector.map Polynomial.C (aux_sym_3790 p k v.1) +
      if v.1 = i then WittVector.teichmuller p Polynomial.X else 0).coeff v.2 := by
  simp [shift, aux_lem_23598]

theorem witt_poly_eq_lem_5 (i : Fin n) (j : ℕ) :
    (WittVector.map Polynomial.C (aux_sym_3790 p k i)).coeff j = Polynomial.C (X (i, j)) := by
  simp [aux_sym_3790]

theorem witt_mvpoly_mem_lem_2 (s : Set (V n)) (l a : ℕ) :
    ((WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])).coeff l).coeff a ∈
      supported k s := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [WittVector.teichmuller_coeff_zero, Polynomial.coeff_X]
    split_ifs
    exacts [Subalgebra.one_mem _, Subalgebra.zero_mem _]
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hl]; simp

theorem aux_decl_429 (i : Fin n) (v : V n) (a : ℕ) :
    (shift p k i (X v)).coeff a ∈ supported k {u | auxDef_2928 u ≤ auxDef_2928 v} := by
  obtain ⟨i', j⟩ := v
  rw [aux_eq_lem_2573]
  by_cases h : i' = i
  · subst h
    simp only [if_true]
    let s : Set (V n) := {u | auxDef_2928 u < auxDef_2928 ((i', j) : V n)}
    let B := Polynomial.liftsRing ((supported k s).toSubring.subtype)
    have h_step_6001 : ∀ G : (MvPolynomial (V n) k)[X], (∀ a, G.coeff a ∈ supported k s) → G ∈ B := by
      intro G hG
      rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts]
      intro a; exact ⟨⟨_, hG a⟩, rfl⟩
    have h_step_7870 : ∀ G ∈ B, ∀ a, G.coeff a ∈ supported k s := by
      intro G hG a
      rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts] at hG
      obtain ⟨⟨x, hx⟩, e⟩ := hG a
      rw [← e]; exact hx
    have hlt : ∀ l < j, auxDef_2928 ((i', l) : V n) < auxDef_2928 ((i', j) : V n) := by
      intro l hl; have := i'.isLt; simp only [auxDef_2928]; nlinarith
    have ha : ∀ l < j, (WittVector.map Polynomial.C (aux_sym_3790 p k i')).coeff l ∈ B := by
      intro l hl; apply h_step_6001; intro a
      rw [witt_poly_eq_lem_5, Polynomial.coeff_C]
      split_ifs
      exacts [(X_mem_supported).2 (hlt l hl), Subalgebra.zero_mem _]
    have hb : ∀ l < j, (WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])).coeff l ∈ B :=
      fun l _ => h_step_6001 _ fun a => witt_mvpoly_mem_lem_2 s l a
    have h_step_6688 := h_step_7870 _ (aux_mem_lem_1764 B j ha hb) a
    have hmono : supported k s ≤ supported k {u | auxDef_2928 u ≤ auxDef_2928 ((i', j) : V n)} :=
      supported_mono fun u (hu : auxDef_2928 u < _) => show auxDef_2928 u ≤ _ from le_of_lt hu
    set x := WittVector.map Polynomial.C (aux_sym_3790 p k i')
    set y := WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])
    have e : (x + y).coeff j = ((x + y).coeff j - x.coeff j - y.coeff j) + x.coeff j + y.coeff j := by
      ring
    rw [e, Polynomial.coeff_add, Polynomial.coeff_add]
    refine Subalgebra.add_mem _ (Subalgebra.add_mem _ (hmono (by simpa using h_step_6688)) ?_)
      (witt_mvpoly_mem_lem_2 _ j a)
    rw [witt_poly_eq_lem_5, Polynomial.coeff_C]
    split_ifs
    exacts [(X_mem_supported).2 (show auxDef_2928 _ ≤ auxDef_2928 _ from le_rfl), Subalgebra.zero_mem _]
  · simp only [h, if_false, add_zero, witt_poly_eq_lem_5, Polynomial.coeff_C]
    split_ifs
    exacts [(X_mem_supported).2 (show auxDef_2928 _ ≤ auxDef_2928 _ from le_rfl), Subalgebra.zero_mem _]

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
  let Φ := mvpolyPolyFinsetDef (k := k) (V n) (auxDef_11020 p)
  have hx : aux_sym_3264 Φ 1 v.2 (WittVector.map Polynomial.C (aux_sym_3790 p k v.1)) := by
    intro j _
    rw [witt_poly_eq_lem_5, coeff_finsupp_iff_of_mvpoly_lem_2]
    intro a c hc
    rw [Polynomial.coeff_C] at hc
    split_ifs at hc with h
    · subst h; rw [MvpolyPolyNs22.finsupp_eq_of_mvpoly_lem_2 hc, MvpolyPolyNs22.finsupp_eq_lem_10]; simp [auxDef_11020]
    · simp at hc
  have hy : aux_sym_3264 Φ 1 v.2 (if v.1 = i then WittVector.teichmuller p
      (Polynomial.X : (MvPolynomial (V n) k)[X]) else 0) := by
    split_ifs
    · apply aux_sym_3264.aux_sym_8355
      rw [coeff_finsupp_iff_of_mvpoly_lem_2]
      intro a c hc
      rw [Polynomial.coeff_X] at hc
      split_ifs at hc with h
      · subst h; rw [← C_1] at hc; rw [MvpolyPolyNs22.eq_zero_of_mvpoly_lem_23 hc]; simp
      · simp at hc
    · exact aux_sym_3264.aux_sym_256
  have := (hx.add hy) v.2 le_rfl
  rw [← aux_eq_lem_2573, coeff_finsupp_iff_of_mvpoly_lem_2] at this
  intro c hc
  have h := this a c hc
  simp only [one_mul] at h
  exact_mod_cast h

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
    AuxNs4561 (auxDef_11020 p) (auxDef_2928 (n := n)) (fun i => shift p k i) where
  aux_sym_717 v := pow_pos (Fact.out : p.Prime).pos _
  aux_sym_2180 := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    change a * n + i = b * n + j at h
    have hi := i.isLt; have hj := j.isLt
    have h1 : a = b := by
      have : (a * n + i) / n = (b * n + j) / n := congrArg (· / n) h
      rwa [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add,
        Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add] at this
    subst h1
    have : (i : ℕ) = j := by omega
    exact Prod.ext (Fin.ext this) rfl
  zero i P := AuxNs4660.coeff_eq_of_mvpoly_lem_50 i P
  hom i v a := AuxNs4660.hom i v a
  supp i v a := AuxNs4660.aux_decl_429 i v a
  ker F hF := by
    by_contra aux_sym_3246
    push Not at aux_sym_3246
    apply of_mvpoly_lem_170 (p := p) _ hF
    rintro ⟨i, j⟩
    refine mvpoly_eq_zero_of_derivation_finset_lem i (AuxNs4660.aux_sym_1508 (p := p) i) ?_ ?_ ?_ (aux_sym_3246 i) j
    · intro v aux_sym_6589
      rw [AuxNs4660.eq_of_mvpoly_lem_211, AuxNs4660.aux_eq_lem_2573]
      simp [aux_sym_6589]
    · rw [AuxNs4660.eq_of_mvpoly_lem_211, AuxNs4660.aux_eq_lem_2573]
      simp [WittVector.add_coeff_zero]
    · intro j hj
      have h := witt_poly_eq_zero_lem_3 (aux_sym_3790 p k i) j hj
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [AuxNs4660.eq_of_mvpoly_lem_211, AuxNs4660.aux_eq_lem_2573]
      simp [aux_sym_3790]

end aux_sym_6310
