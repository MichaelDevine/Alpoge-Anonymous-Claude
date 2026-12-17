import Proofs.MvPolynomial.MvpolyPolyFinrank23
import Proofs.MvPolynomial.MvpolyPolySubmodule39

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444

section Weight

variable {φ S : Type} [CommRing S] (u : φ → ℕ)

private theorem of_mvpoly_lem_349 {p q : MvPolynomial φ S} {y : ℕ} (hp : AuxNs4017 u p y)
    (hq : AuxNs4017 u q y) :
    AuxNs4017 u (p + q) y := by
  classical
  intro b hb
  rcases Finset.mem_union.1 (MvPolynomial.support_add hb) with h | h
  exacts [hp b h, hq b h]

private theorem of_mvpoly_lem_90 {p q : MvPolynomial φ S} {y y' : ℕ} (hp : AuxNs4017 u p y)
    (hq : AuxNs4017 u q y') :
    AuxNs4017 u (p * q) (y + y') := by
  classical
  intro b hb
  obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p q hb)
  rw [map_add]
  exact add_le_add (hp c hc) (hq d hd)

private theorem of_mvpoly_lem_151 {p : MvPolynomial φ S} {y y' : ℕ} (hp : AuxNs4017 u p y) (h : y ≤ y') :
    AuxNs4017 u p y' :=
  fun b hb => (hp b hb).trans h

private theorem mvpoly_lem_50 (c : S) : AuxNs4017 u (C c : MvPolynomial φ S) 0 := by
  classical
  intro b hb
  rw [C_apply] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp

private theorem of_mvpoly_lem_179 {p : MvPolynomial φ S} {y : ℕ} (hp : AuxNs4017 u p y) (n : ℕ) :
    AuxNs4017 u (p ^ n) (n * y) := by
  induction n with
  | zero => simpa using mvpoly_lem_50 u (1 : S)
  | succ n ih => simpa [pow_succ, add_mul] using of_mvpoly_lem_90 u ih hp

private theorem mvpoly_lem_90 (v : φ) : AuxNs4017 u (X v : MvPolynomial φ S) (u v) := by
  classical
  intro b hb
  have hX : (X v : MvPolynomial φ S) = monomial (Finsupp.single v 1) 1 := rfl
  rw [hX] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem sum_of_finset_lem_6 {ι : Type} (s : Finset ι) (p : ι → MvPolynomial φ S) {y : ℕ}
    (hp : ∀ i ∈ s, AuxNs4017 u (p i) y) : AuxNs4017 u (∑ i ∈ s, p i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => intro b hb; simp at hb
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact of_mvpoly_lem_349 u (hp i (Finset.mem_insert_self _ _))
        (ih fun j hj => hp j (Finset.mem_insert_of_mem hj))

private theorem of_mvpoly_lem_295 (v : φ) (aux_sym_6589 : 0 < u v) {q : MvPolynomial φ S}
    (hq : AuxNs4017 u (q - X v) (u v - 1)) (a : ℕ) : AuxNs4017 u (q ^ a - X v ^ a) (a * u v - 1) := by
  obtain ⟨w', hw'⟩ : ∃ w', u v = w' + 1 := ⟨u v - 1, by omega⟩
  have hq' : q = (q - X v) + X v := by ring
  rw [hq', add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_sub_cancel_right]
  refine sum_of_finset_lem_6 u _ _ fun m hm => ?_
  have hm : m + 1 ≤ a := Finset.mem_range.1 hm
  obtain ⟨k, rfl⟩ : ∃ k, a = m + 1 + k := ⟨a - (m + 1), by omega⟩
  have h1 := of_mvpoly_lem_90 u (of_mvpoly_lem_90 u (of_mvpoly_lem_179 u hq (m + 1))
      (of_mvpoly_lem_179 u (mvpoly_lem_90 u v) (m + 1 + k - (m + 1))))
    (by simpa using mvpoly_lem_50 u ((m + 1 + k).choose (m + 1) : S))
  refine of_mvpoly_lem_151 u (by simpa using h1) ?_
  rw [hw']
  simp only [Nat.add_sub_cancel]
  apply Nat.le_sub_of_add_le
  nlinarith

end Weight

section Abstract

variable {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]

private theorem le_of_submodule_lem_29 (T : Submodule R A) (F : ℕ → Submodule R A) (g : ℕ) (hg : 0 < g)
    (hmul : ∀ y y', F y * F y' ≤ F (y + y')) (hmono : ∀ {y y'}, y ≤ y' → F y ≤ F y')
    (hT : ∀ n, T ^ n ≤ F (n * g)) (n : ℕ) :
    (T ⊔ F (g - 1)) ^ (n + 1) ≤ T ^ (n + 1) ⊔ F ((n + 1) * g - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (n + 1 + 1) * g = (n + 1) * g + g := by rw [add_mul, one_mul]
    have h_step_7668 : T ≤ F g := by simpa using hT 1
    have hgn : g ≤ (n + 1) * g := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans (Submodule.mul_le.2 fun x hx y hy => ?_)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨t, ht, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
    have e1 : p * t ∈ T ^ (n + 1 + 1) := by rw [pow_succ]; exact Submodule.mul_mem_mul hp ht
    have e2 : p * c ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul (hT _ hp) hc))
    have aux_sym_7858 : q * t ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul hq (h_step_7668 ht)))
    have aux_sym_755 : q * c ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul hq hc))
    rw [mul_add (p + q) t c, add_mul p q t, add_mul p q c]
    exact add_mem (add_mem (Submodule.mem_sup_left e1) (Submodule.mem_sup_right aux_sym_7858))
      (add_mem (Submodule.mem_sup_right e2) (Submodule.mem_sup_right aux_sym_755))

end Abstract

section Ring

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]

private def mvpolyPolyAlgHomDef_30 (h_step_32496 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    MvPolynomial φ L →ₐ[L] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  (MvPolynomial.mapAlgHom Polynomial.CAlgHom).comp h_step_32496

private def auxDef_8129 (h_step_32496 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    Polynomial (MvPolynomial φ L) →ₐ[L] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  Polynomial.eval₂AlgHom (mvpolyPolyAlgHomDef_30 h_step_32496) (C Polynomial.X) fun _ => Commute.all _ _

private def mvpolyPolyLinearMapDef_3 (h_step_32496 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    MvPolynomial φ L →ₗ[K] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  (LinearMap.mulLeft K (C Polynomial.X)).comp ((mvpolyPolyAlgHomDef_30 h_step_32496).restrictScalars K).toLinearMap

private def mvpolyPolySubmoduleDef_3 (h_step_32496 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L))
    (U : Submodule K (MvPolynomial φ L)) :
    Submodule (MvPolynomial φ L) (MvPolynomial φ (Polynomial (MvPolynomial φ L))) :=
  Submodule.span _ (U.map (mvpolyPolyLinearMapDef_3 h_step_32496) : Set (MvPolynomial φ (Polynomial (MvPolynomial φ L))))

variable (h_step_32496 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L))

private theorem mvpoly_poly_lem_29 (q : MvPolynomial φ L) : mvpolyPolyAlgHomDef_30 h_step_32496 q =
    MvPolynomial.map Polynomial.C (h_step_32496 q) := rfl

private theorem poly_of_mvpoly_lem_11 (q : MvPolynomial φ L) : auxDef_8129 h_step_32496 (Polynomial.C q) =
    mvpolyPolyAlgHomDef_30 h_step_32496 q := by
  simp [auxDef_8129]

private theorem poly_eq_of_mvpoly_lem (q : MvPolynomial φ L) :
    auxDef_8129 h_step_32496 (Polynomial.monomial 1 q) = C Polynomial.X * mvpolyPolyAlgHomDef_30 h_step_32496 q := by
  simp [auxDef_8129, mul_comm]

private theorem poly_mem_of_mvpoly_submodule_lem {U : Submodule K (MvPolynomial φ L)} {q : MvPolynomial φ L} (hq : q ∈ U) :
    C Polynomial.X * mvpolyPolyAlgHomDef_30 h_step_32496 q ∈ mvpolyPolySubmoduleDef_3 h_step_32496 U :=
  Submodule.subset_span ⟨q, hq, rfl⟩

private theorem of_mvpoly_submodule_lem {U : Submodule K (MvPolynomial φ L)} (hU : U.FG) : (mvpolyPolySubmoduleDef_3 h_step_32496 U).FG := by
  obtain ⟨S, hS⟩ := hU.map (mvpolyPolyLinearMapDef_3 h_step_32496)
  refine ⟨S, ?_⟩
  rw [mvpolyPolySubmoduleDef_3, ← hS, Submodule.span_span_of_tower K]

variable (w : φ → ℕ) (g : ℕ)

private theorem mvpoly_poly_mem_of_submodule_lem_2 {U : Submodule K (MvPolynomial φ L)}
    (hU : Ideal.span (U : Set (MvPolynomial φ L)) = ⊤) :
    ∃ y, (C Polynomial.X : MvPolynomial φ (Polynomial (MvPolynomial φ L))) ∈ mvpolyPolySubmoduleDef w g
        (mvpolyPolySubmoduleDef_3 h_step_32496 U) y := by
  classical
  have hbound : ∀ q : MvPolynomial φ (MvPolynomial φ L), ∃ y, AuxNs4017 w q y :=
    fun q => ⟨q.support.sup (weight w), fun b hb => Finset.le_sup hb⟩
  let J : Ideal (MvPolynomial φ L) :=
    { carrier := {q | ∃ y, C Polynomial.X * mvpolyPolyAlgHomDef_30 h_step_32496 q ∈ mvpolyPolySubmoduleDef w g (mvpolyPolySubmoduleDef_3 h_step_32496 U) y}
      add_mem' := by
        rintro q q' ⟨y, hy⟩ ⟨y', hy'⟩
        refine ⟨y + y', ?_⟩
        rw [map_add, mul_add]
        exact add_mem (aux_le_lem_8485 _ _ _ (Nat.le_add_right _ _) hy)
          (aux_le_lem_8485 _ _ _ (Nat.le_add_left _ _) hy')
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c q ⟨y, hy⟩
        obtain ⟨y', hy'⟩ := hbound (h_step_32496 c)
        refine ⟨y' + y, ?_⟩
        have e : C Polynomial.X * mvpolyPolyAlgHomDef_30 h_step_32496 (c • q) =
            mvpolyPolyAlgHomDef_30 h_step_32496 c * (C Polynomial.X * mvpolyPolyAlgHomDef_30 h_step_32496 q) := by
          rw [smul_eq_mul, map_mul]; ring
        rw [e]
        exact aux_le_lem_5200 _ _ _ _ _
            (Submodule.mul_mem_mul (mvpoly_poly_mem_lem_6 _ _ _ hy') hy) }
  have h_step_9611 : Ideal.span (U : Set (MvPolynomial φ L)) ≤ J := by
    refine Ideal.span_le.2 fun q hq => ?_
    exact ⟨g, aux_le_lem_10076 _ _ _ (poly_mem_of_mvpoly_submodule_lem h_step_32496 hq)⟩
  obtain ⟨y, hy⟩ : (1 : MvPolynomial φ L) ∈ J := h_step_9611 (hU ▸ Submodule.mem_top)
  exact ⟨y, by simpa using hy⟩

end Ring

section Relation

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]
  (h_step_32496 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (w : φ → ℕ) (g : ℕ)
  {U : Submodule K (MvPolynomial φ L)} (a : φ → ℕ)

private theorem mvpoly_poly_lem_5 (v : φ) : auxDef_8129 h_step_32496 (Polynomial.C (X v ^ a v)) =
    X v ^ a v + MvPolynomial.map Polynomial.C (h_step_32496 (X v) ^ a v - X v ^ a v) := by
  rw [poly_of_mvpoly_lem_11, mvpoly_poly_lem_29]
  simp only [map_pow, map_sub, MvPolynomial.map_X]
  ring

private theorem comap_le_lem_5 (aux_sym_903 : ∀ v, a v * w v = g)
    (hlead : ∀ v, AuxNs4017 w (h_step_32496 (X v) - X v) (w v - 1)) :
    aux_sym_5523 U a ≤ ((mvpolyPolySubmoduleDef w g (mvpolyPolySubmoduleDef_3 h_step_32496 U) g).restrictScalars K).comap
        ((auxDef_8129 h_step_32496).restrictScalars K).toLinearMap := by
  refine sup_le (Submodule.span_le.2 ?_) (Submodule.map_le_iff_le_comap.2 fun x hx => ?_)
  · rintro _ ⟨v, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem,
        AlgHom.toLinearMap_apply,
      AlgHom.coe_restrictScalars']
    rw [poly_of_mvpoly_lem_11, mvpoly_poly_lem_29, map_pow]
    refine mvpoly_poly_mem_lem_6 _ _ _ ?_
    have hw : AuxNs4017 w (h_step_32496 (X v)) (w v) := by
      have := of_mvpoly_lem_349 w (of_mvpoly_lem_151 _ (hlead v) (Nat.sub_le _ _)) (mvpoly_lem_90 w v)
      simpa using this
    have := of_mvpoly_lem_179 w hw (a v)
    rwa [aux_sym_903 v] at this
  · simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
      AlgHom.coe_restrictScalars', LinearMap.coe_restrictScalars]
    rw [poly_eq_of_mvpoly_lem]
    exact aux_le_lem_10076 _ _ _ (poly_mem_of_mvpoly_submodule_lem h_step_32496 hx)

private theorem mvpoly_poly_le_lem_19 (aux_sym_903 : ∀ v, a v * w v = g)
    (hlead : ∀ v, AuxNs4017 w (h_step_32496 (X v) - X v) (w v - 1))
    (n : ℕ) : Submodule.span L (aux_sym_5523 U a : Set (Polynomial (MvPolynomial φ L))) ^ n ≤
      ((mvpolyPolySubmoduleDef w g (mvpolyPolySubmoduleDef_3 h_step_32496 U) (n * g)).restrictScalars L).comap
          (auxDef_8129 h_step_32496).toLinearMap := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
        map_one, zero_mul]
    simpa using mvpoly_poly_mem_lem_6 w g (mvpolyPolySubmoduleDef_3 h_step_32496 U) (mvpoly_lem_50 w (1 : MvPolynomial φ L))
  | succ n ih =>
    rw [pow_succ, Submodule.mul_le]
    intro x hx y hy
    have hy' : auxDef_8129 h_step_32496 y ∈ mvpolyPolySubmoduleDef w g (mvpolyPolySubmoduleDef_3 h_step_32496 U) g :=
      (Submodule.span_le (p := ((mvpolyPolySubmoduleDef w g (mvpolyPolySubmoduleDef_3 h_step_32496 U) g).restrictScalars L).comap
          (auxDef_8129 h_step_32496).toLinearMap)).2
        (fun z hz => by
          have := comap_le_lem_5 h_step_32496 w g a aux_sym_903 hlead hz
          simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem,
              AlgHom.toLinearMap_apply,
            AlgHom.coe_restrictScalars'] at this ⊢
          exact this) hy
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
        map_mul]
    rw [add_mul, one_mul]
    exact aux_le_lem_5200 _ _ _ _ _ (Submodule.mul_mem_mul (ih hx) hy')

end Relation

section Power

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]
  (h_step_32496 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (w : φ → ℕ) (g : ℕ)
  {U : Submodule K (MvPolynomial φ L)} (a : φ → ℕ)

private theorem aux_lem_1212 (hg : 0 < g) (aux_sym_903 : ∀ v, a v * w v = g)
    (hlead : ∀ v, AuxNs4017 w (h_step_32496 (X v) - X v) (w v - 1)) (v : φ) :
    AuxNs4017 w (h_step_32496 (X v) ^ a v - X v ^ a v) (g - 1) := by
  have hw : 0 < w v := Nat.pos_of_ne_zero fun h => by
    have := aux_sym_903 v; rw [h, mul_zero] at this; omega
  have := of_mvpoly_lem_295 w v hw (hlead v) (a v)
  rwa [aux_sym_903 v] at this

private theorem mvpoly_poly_le_of_ideal_lem (hg : 0 < g) (aux_sym_903 : ∀ v, a v * w v = g)
    (hlead : ∀ v, AuxNs4017 w (h_step_32496 (X v) - X v) (w v - 1)) (f₀ : MvPolynomial φ L)
    (h : φ → MvPolynomial φ L) (s : ℕ)
    (hs : Submodule.span L (aux_sym_5523 U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
          (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
        Submodule.span L (aux_sym_5523 U a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
      ⨆ j ≤ s, Submodule.span L (aux_sym_5523 U a : Set (Polynomial (MvPolynomial φ L))) ^ j)
    (I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial φ L))))
    (hI0 : C Polynomial.X * mvpolyPolyAlgHomDef_30 h_step_32496 f₀ ∈ I)
    (h_step_39728 : ∀ v, X v ^ a v + C Polynomial.X * mvpolyPolyAlgHomDef_30 h_step_32496 (h v) ∈ I) :
    Submodule.span L (aux_sym_5523 U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      ((I.restrictScalars (MvPolynomial φ L) ⊔ mvpolyPolySubmoduleDef w g (mvpolyPolySubmoduleDef_3 h_step_32496 U)
          ((s + 1) * g - 1)).restrictScalars L).comap
        (auxDef_8129 h_step_32496).toLinearMap := by
  have hV : Submodule.span L (insert (Polynomial.monomial 1 f₀)
      (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) ≤
      ((I.restrictScalars (MvPolynomial φ L) ⊔ mvpolyPolySubmoduleDef w g (mvpolyPolySubmoduleDef_3 h_step_32496 U)
          (g - 1)).restrictScalars L).comap (auxDef_8129 h_step_32496).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ (rfl | ⟨v, rfl⟩)
    · simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem,
          AlgHom.toLinearMap_apply]
      rw [poly_eq_of_mvpoly_lem]
      exact Submodule.mem_sup_left hI0
    · simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem,
          AlgHom.toLinearMap_apply]
      rw [map_add, mvpoly_poly_lem_5, poly_eq_of_mvpoly_lem]
      rw [show X v ^ a v + MvPolynomial.map Polynomial.C (h_step_32496 (X v) ^ a v - X v ^ a v) +
          C Polynomial.X * mvpolyPolyAlgHomDef_30 h_step_32496 (h v) = (X v ^ a v + C Polynomial.X * mvpolyPolyAlgHomDef_30 h_step_32496 (h v)) +
          MvPolynomial.map Polynomial.C (h_step_32496 (X v) ^ a v - X v ^ a v) by ring]
      exact Submodule.add_mem_sup (h_step_39728 v)
        (mvpoly_poly_mem_lem_6 _ _ _ (aux_lem_1212 h_step_32496 w g a hg aux_sym_903 hlead v))
  refine hs.trans (sup_le ?_ (iSup₂_le fun j hj => ?_))
  · rw [Submodule.mul_le]
    intro x hx y hy
    have hx' := hV hx
    have hy' := mvpoly_poly_le_lem_19 h_step_32496 w g a aux_sym_903 hlead s hy
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem,
        AlgHom.toLinearMap_apply] at hx' hy' ⊢
    rw [map_mul]
    obtain ⟨i, hi, e, he, h_step_15621⟩ := Submodule.mem_sup.1 hx'
    rw [← h_step_15621, add_mul i e]
    refine Submodule.add_mem_sup (I.mul_mem_right _ hi) ?_
    refine aux_le_lem_8485 _ _ _ ?_
        (aux_le_lem_5200 _ _ _ _ _ (Submodule.mul_mem_mul he hy'))
    rw [add_mul s 1 g, one_mul]
    omega
  · intro x hx
    have := mvpoly_poly_le_lem_19 h_step_32496 w g a aux_sym_903 hlead j hx
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem,
        AlgHom.toLinearMap_apply] at this ⊢
    refine Submodule.mem_sup_right (aux_le_lem_8485 _ _ _ ?_ this)
    have := Nat.mul_le_mul_right g hj
    rw [add_mul s 1 g, one_mul]
    omega

private theorem mvpoly_poly_le_of_ideal_lem_2 (hg : 0 < g) (aux_sym_903 : ∀ v, a v * w v = g)
    (hlead : ∀ v, AuxNs4017 w (h_step_32496 (X v) - X v) (w v - 1)) (f₀ : MvPolynomial φ L)
    (h : φ → MvPolynomial φ L) (s : ℕ)
    (hs : Submodule.span L (aux_sym_5523 U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
          (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
        Submodule.span L (aux_sym_5523 U a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
      ⨆ j ≤ s, Submodule.span L (aux_sym_5523 U a : Set (Polynomial (MvPolynomial φ L))) ^ j)
    (I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial φ L))))
    (hI0 : C Polynomial.X * mvpolyPolyAlgHomDef_30 h_step_32496 f₀ ∈ I)
    (h_step_39728 : ∀ v, X v ^ a v + C Polynomial.X * mvpolyPolyAlgHomDef_30 h_step_32496 (h v) ∈ I) :
    (Submodule.span (MvPolynomial φ L) (Set.range fun v =>
        (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L)))) ⊔ mvpolyPolySubmoduleDef_3 h_step_32496 U) ^ (s + 1) ≤
      I.restrictScalars (MvPolynomial φ L) ⊔ mvpolyPolySubmoduleDef w g (mvpolyPolySubmoduleDef_3 h_step_32496 U)
          ((s + 1) * g - 1) := by
  let T : Submodule (MvPolynomial φ L) (MvPolynomial φ (Polynomial (MvPolynomial φ L))) :=
      Submodule.span _
    ((Submodule.span L (aux_sym_5523 U a : Set (Polynomial (MvPolynomial φ L)))).map
        (auxDef_8129 h_step_32496).toLinearMap : Set _)
  have h_step_26337 : ∀ y ∈ Submodule.span L (aux_sym_5523 U a : Set (Polynomial (MvPolynomial φ L))),
      auxDef_8129 h_step_32496 y ∈ T :=
    fun y hy => Submodule.subset_span (Submodule.mem_map_of_mem hy)
  have h_step_17555 : ∀ n, T ^ n ≤ mvpolyPolySubmoduleDef w g (mvpolyPolySubmoduleDef_3 h_step_32496 U) (n * g) := by
    intro n
    refine (Submodule.span_pow _ _).le.trans
        ((Submodule.span_mono (Submodule.pow_subset_pow _)).trans ?_)
    rw [← Submodule.map_pow, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact mvpoly_poly_le_lem_19 h_step_32496 w g a aux_sym_903 hlead n hy
  have aux_sym_9572 : Submodule.span (MvPolynomial φ L) (Set.range fun v =>
      (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L)))) ⊔ mvpolyPolySubmoduleDef_3 h_step_32496 U ≤
      T ⊔ mvpolyPolySubmoduleDef w g (mvpolyPolySubmoduleDef_3 h_step_32496 U) (g - 1) := by
    refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨v, rfl⟩
      have hY : (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L))) =
          auxDef_8129 h_step_32496 (Polynomial.C (X v ^ a v)) -
          MvPolynomial.map Polynomial.C (h_step_32496 (X v) ^ a v - X v ^ a v) := by
        rw [mvpoly_poly_lem_5]; ring
      simp only [SetLike.mem_coe]
      rw [hY]
      exact Submodule.sub_mem_sup (h_step_26337 _ (Submodule.subset_span (Submodule.mem_sup_left
        (Submodule.subset_span ⟨v, rfl⟩))))
        (mvpoly_poly_mem_lem_6 _ _ _ (aux_lem_1212 h_step_32496 w g a hg aux_sym_903 hlead v))
    · rintro _ ⟨q, hq, rfl⟩
      refine Submodule.mem_sup_left ?_
      have e : mvpolyPolyLinearMapDef_3 (K := K) h_step_32496 q = auxDef_8129 h_step_32496 (Polynomial.monomial 1 q) := by
        rw [poly_eq_of_mvpoly_lem]; rfl
      rw [e]
      exact h_step_26337 _ (Submodule.subset_span (Submodule.mem_sup_right (Submodule.mem_map_of_mem hq)))
  have aux_sym_9278 : T ^ (s + 1) ≤ I.restrictScalars (MvPolynomial φ L) ⊔ mvpolyPolySubmoduleDef w g (mvpolyPolySubmoduleDef_3 h_step_32496 U)
      ((s + 1) * g - 1) := by
    refine (Submodule.span_pow _ _).le.trans
        ((Submodule.span_mono (Submodule.pow_subset_pow _)).trans ?_)
    rw [← Submodule.map_pow, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact mvpoly_poly_le_of_ideal_lem h_step_32496 w g a hg aux_sym_903 hlead f₀ h s hs I hI0 h_step_39728 hy
  calc _ ≤ (T ⊔ mvpolyPolySubmoduleDef w g (mvpolyPolySubmoduleDef_3 h_step_32496 U) (g - 1)) ^ (s + 1) := pow_le_pow_left' aux_sym_9572 _
    _ ≤ T ^ (s + 1) ⊔ mvpolyPolySubmoduleDef w g (mvpolyPolySubmoduleDef_3 h_step_32496 U) ((s + 1) * g - 1) :=
      le_of_submodule_lem_29 T _ g hg (aux_le_lem_5200 _ _ _) (aux_le_lem_8485 _ _ _) h_step_17555 s
    _ ≤ _ := sup_le aux_sym_9278 le_sup_right

end Power

theorem aux_lem_20600 : auxDef_2874 := by
  intro h_step_32633 hnorm σ φ K _ _ _ _ w f τ U a γ g h_step_10328
  classical
  have hg : 0 < g := lt_of_le_of_lt (Nat.zero_le _) h_step_10328.lt
  have ha : ∀ v, a v ≠ 0 := fun v h => by have := h_step_10328.box v; rw [h, zero_mul] at this; omega
  obtain ⟨f₁, hf₁, h₁, s, hh₁, hs⟩ := mvpoly_poly_le_lem_33 (K := K)
      (L := aux_sym_10545 f K) h_step_32633 hnorm
    (U.map (algHomAevalDef_4 f).toLinearMap) (h_step_10328.fg.map _) a ha
  obtain ⟨f₀, hf₀, rfl⟩ := Submodule.mem_map.1 hf₁
  choose h hh h_step_45416 using fun v => Submodule.mem_map.1 (hh₁ v)
  simp only [AlgHom.toLinearMap_apply] at hs h_step_45416
  have hlift : ∀ Q, mvpolyPolyRingHomDef_13 f (aux_sym_4232 τ Q) =
      C Polynomial.X * mvpolyPolyAlgHomDef_30 (mvpolyAlgHomAevalDef_7 f τ) (algHomAevalDef_4 f Q) := by
    intro Q
    rw [mvpoly_poly_lem_29, mvpoly_eq_of_alg_hom_lem f τ h_step_10328.shift.base]
    simp only [mvpolyPolyRingHomDef_13, aux_sym_4232, map_mul, MvPolynomial.map_C, Polynomial.coe_mapRingHom,
        Polynomial.map_X,
      MvPolynomial.map_map]
    rw [show (Polynomial.mapRingHom (algHomAevalDef_4 f (K := K)).toRingHom).comp Polynomial.C =
        Polynomial.C.comp (algHomAevalDef_4 f (K := K)).toRingHom from RingHom.ext fun x =>
            Polynomial.map_C _]
  have hlead : ∀ v, AuxNs4017 (w ∘ f) (mvpolyAlgHomAevalDef_7 f τ (X v) - X v) ((w ∘ f) v - 1) := by
    intro v β hβ
    have h1 : mvpolyAlgHomAevalDef_7 f τ (X v) - X v =
        MvPolynomial.map (algHomAevalDef_4 f (K := K)).toRingHom (τ (X (f v)) - X v) := by
      simp [mvpolyAlgHomAevalDef_7, map_sub]
    rw [h1] at hβ
    have := h_step_10328.shift.lead v β (MvPolynomial.support_map_subset _ _ hβ)
    simp only [Function.comp_apply]
    omega
  have h_step_26873 : Ideal.span ((U.map (algHomAevalDef_4 f).toLinearMap :
      Submodule K (MvPolynomial φ (aux_sym_10545 f K))) :
      Set (MvPolynomial φ (aux_sym_10545 f K))) = ⊤ := by
    obtain ⟨R, hR, h_step_12408, hRs⟩ := h_step_10328.aux_sym_6206
    refine Ideal.eq_top_of_isUnit_mem _ ?_ (of_mvpoly_lem_232 f h_step_12408 hRs)
    rw [Submodule.map_coe, AlgHom.coe_toLinearMap, ← Ideal.map_span]
    exact Ideal.mem_map_of_mem _ hR
  let G : Set (MvPolynomial φ (Polynomial (MvPolynomial σ K))) :=
    insert (aux_sym_4232 τ f₀) (Set.range fun v => X v ^ a v + aux_sym_4232 τ (h v))
  have hI0 : C Polynomial.X * mvpolyPolyAlgHomDef_30 (mvpolyAlgHomAevalDef_7 f τ) (algHomAevalDef_4 f f₀) ∈ Ideal.span
      (mvpolyPolyRingHomDef_13 f '' G) := by
    rw [← hlift]
    exact Ideal.subset_span ⟨_, Set.mem_insert _ _, rfl⟩
  have h_step_39728 : ∀ v, X v ^ a v + C Polynomial.X * mvpolyPolyAlgHomDef_30 (mvpolyAlgHomAevalDef_7 f τ) (h₁ v) ∈ Ideal.span
      (mvpolyPolyRingHomDef_13 f '' G) := by
    intro v
    rw [← h_step_45416 v, ← hlift]
    have e : mvpolyPolyRingHomDef_13 f (X v ^ a v + aux_sym_4232 τ (h v)) =
        X v ^ a v + mvpolyPolyRingHomDef_13 f (aux_sym_4232 τ (h v)) := by
      simp [mvpolyPolyRingHomDef_13]
    rw [← e]
    exact Ideal.subset_span ⟨_, Set.mem_insert_of_mem _ ⟨v, rfl⟩, rfl⟩
  obtain ⟨p, hp, hpI⟩ := mvpoly_poly_mem_of_submodule_lem (w ∘ f) g _ a s _ hg h_step_10328.box
    (of_mvpoly_submodule_lem (mvpolyAlgHomAevalDef_7 f τ) (h_step_10328.fg.map _))
    (mvpoly_poly_le_of_ideal_lem_2 (mvpolyAlgHomAevalDef_7 f τ) (w ∘ f) g a hg h_step_10328.box hlead _ h₁ s hs _ hI0 h_step_39728)
    (mvpoly_poly_mem_of_submodule_lem_2 (mvpolyAlgHomAevalDef_7 f τ) (w ∘ f) g h_step_26873)
  obtain ⟨M, aux_sym_7333, hMs, hMI⟩ := mvpoly_poly_ne_zero_lem_2 f G p hp hpI
  exact ⟨f₀, hf₀, h, M, hh, aux_sym_7333, hMs, hMI⟩

end aux_sym_5167.aux_sym_9444
