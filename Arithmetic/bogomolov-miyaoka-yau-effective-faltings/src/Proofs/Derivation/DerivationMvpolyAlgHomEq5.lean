module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation44

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ}
  {E K L L' L'' : Type} [Field E] [Field K] [Field L] [Field L'] [Field L''] [Algebra k E] [Algebra k K]
  [Algebra k L] [Algebra k L'] [Algebra k L'']

private theorem aeval_eq_of_mvpoly_lem_114 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

private theorem aeval_eq_of_mvpoly_alg_hom_lem_5 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem aeval_eq_of_mvpoly_alg_hom_lem_19 {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) (x y : Fin (r + 1) → A) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval (Sum.elim (fun l => f (x l)) fun l => f (y l)) p = f (aeval (Sum.elim x y) p) := by
  have : (Sum.elim (fun l => f (x l)) fun l => f (y l)) = fun s => f (Sum.elim x y s) := by
    funext s; cases s <;> rfl
  rw [this, aeval_eq_of_mvpoly_alg_hom_lem_5]

private theorem aeval_eq_of_derivation_lem_3 (D : Derivation k L L) (x : Fin (r + 1) → L) (p : MvPolynomial (Fin (r + 1)) k) :
    D (aeval x p) = ∑ l, D (x l) * aeval x (pderiv l p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, Finset.mul_sum, pderiv_X,
      Pi.single_apply, map_add, mul_add, Finset.sum_add_distrib]
    simp [apply_ite, mul_comm, mul_left_comm]

private theorem of_derivation_aeval_lem_3 {x : Fin (r + 1) → L} (hx : x ≠ 0) (h : ∀ i, aeval x (ρ i) = 0)
    (D : Derivation k L L) : aux_sym_5167.AuxNs3151.AuxNs332 ρ x (fun l => D (x l)) :=
  ⟨hx, fun i => ⟨h i, by rw [← aeval_eq_of_derivation_lem_3, h i, map_zero]⟩⟩

theorem mvpoly_aeval_eq_lem_117 {E : Type} [CommRing E] (q : MvPolynomial (Fin (r + 1)) E) (b : Fin (r + 1)) (N : ℕ)
    (hN : q.totalDegree ≤ N) : ∃ p : MvPolynomial (Fin (r + 1)) E, p.IsHomogeneous N ∧
      ∀ (R : Type) [CommRing R] [Algebra E R] (x : Fin (r + 1) → R), x b = 1 → aeval x p = aeval x q := by
  classical
  refine ⟨∑ j ∈ Finset.range (q.totalDegree + 1), X b ^ (N - j) * homogeneousComponent j q, ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro j hj
    have h_step_29609 : j ≤ N := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hN
    have := ((isHomogeneous_X E b).pow (N - j)).mul (homogeneousComponent_isHomogeneous j q)
    rwa [one_mul, Nat.sub_add_cancel h_step_29609] at this
  · intro R _ _ x hx
    conv_rhs => rw [← sum_homogeneousComponent q]
    simp [map_sum, hx]

namespace AuxNs3590

theorem AuxStruct13.aux_lem_21389 (P : ω.AuxStruct13 L) : P.AuxNs346 P.1.rep := ⟨P.1.rep_nonzero, P.1.mk_rep⟩
theorem AuxStruct13.AuxNs346.aux_sym_356 {P : ω.AuxStruct13 L} {x} (h : P.AuxNs346 x) : x ≠ 0 := h.1
theorem AuxStruct13.AuxNs346.smul {P : ω.AuxStruct13 L} {x} (h : P.AuxNs346 x) {u : L} (hu : u ≠ 0) : P.AuxNs346 (u • x) := by
  obtain ⟨hx, hP⟩ := h
  refine ⟨smul_ne_zero hu hx, ?_⟩
  rw [← hP]
  exact (Projectivization.mk_eq_mk_iff' L _ _ _ _).2 ⟨u, rfl⟩
theorem AuxStruct13.AuxNs346.aux_lem_11091 {P : ω.AuxStruct13 L} {x y} (h : P.AuxNs346 x) (h' : P.AuxNs346 y) : ∃ u : L, u ≠ 0 ∧ y = u • x := by
  obtain ⟨hx, hP⟩ := h
  obtain ⟨hy, hQ⟩ := h'
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' L y x hy hx).1 (hQ.trans hP.symm)
  refine ⟨a, ?_, ha.symm⟩
  rintro rfl
  exact hy (by rw [← ha, zero_smul])
theorem AuxStruct13.AuxNs346.ext {P Q : ω.AuxStruct13 L} {x} (h : P.AuxNs346 x) (h' : Q.AuxNs346 x) : P = Q :=
  Subtype.ext (h.2.symm.trans h'.2)
theorem AuxStruct13.AuxNs346.aux_lem_175 {P : ω.AuxStruct13 L} {x} (h : P.AuxNs346 x) : InteriorInternal ω.Λ x := by
  obtain ⟨u, hu, hx⟩ := AuxStruct13.AuxNs346.aux_lem_11091 (AuxStruct13.aux_lem_21389 P) h
  obtain ⟨o, ho, h0⟩ := P.2.2
  exact ⟨o, ho, by rw [hx, Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero hu h0⟩
omit [Algebra k E] in
private theorem aeval_iff_of_mvpoly_lem_12 [Algebra E L] {P : ω.AuxStruct13 L} {x} (h : P.AuxNs346 x)
    {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := AuxStruct13.AuxNs346.aux_lem_11091 h (AuxStruct13.aux_lem_21389 P)
  rw [hx, aeval_eq_of_mvpoly_lem_114 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem AuxStruct13.AuxNs346.aeval_lem_2 (hρ : AuxNs70 ρ) {P : ω.AuxStruct13 L} {x} (h : P.AuxNs346 x) (i : ι) :
    aeval x (ρ i) = 0 := by
  obtain ⟨e, he⟩ := hρ i
  exact (aeval_iff_of_mvpoly_lem_12 h he).1 (P.2.1 i)
theorem AuxStruct13.aux_sym_4080 (hρ : AuxNs70 ρ) {x : Fin (r + 1) → L} (h : ∀ i, aeval x (ρ i) = 0)
    (hx : InteriorInternal ω.Λ x) : ∃ P : ω.AuxStruct13 L, P.AuxNs346 x := by
  have hx0 : x ≠ 0 := by
    obtain ⟨o, -, ho⟩ := hx
    exact fun h0 => ho (by simp [h0])
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' L (Projectivization.mk L x hx0).rep x
    (Projectivization.mk L x hx0).rep_nonzero hx0).1 (Projectivization.mk L x hx0).mk_rep
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact (Projectivization.mk L x hx0).rep_nonzero (by rw [← ha, zero_smul])
  refine ⟨⟨Projectivization.mk L x hx0, fun i => ?_, ?_⟩, hx0, rfl⟩
  · obtain ⟨e, he⟩ := hρ i
    rw [← ha, aeval_eq_of_mvpoly_lem_114 he, h i, mul_zero]
  · obtain ⟨o, ho, h0⟩ := hx
    exact ⟨o, ho, by rw [← ha, Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero ha0 h0⟩
theorem AuxStruct13.aux_exists_lem_557 (hρ : AuxNs70 ρ) (P : ω.AuxStruct13 L) : ∃ o x, ω.auxDef_5983 o x ∧ P.AuxNs346 x := by
  obtain ⟨o, ho, h0⟩ := P.2.2
  have h := AuxStruct13.AuxNs346.smul (AuxStruct13.aux_lem_21389 P) (inv_ne_zero h0)
  exact ⟨o, _, ⟨ho, by simp [h0], AuxStruct13.AuxNs346.aeval_lem_2 hρ h⟩, h⟩
omit [Algebra k E] in
theorem AuxStruct13.AuxNs346.aux_sym_7477 [Algebra E L] {σ : ι' → MvPolynomial (Fin (r + 1)) E} (hσ : AuxNs70 σ)
    {P : ω.AuxStruct13 L} {x} (h : P.AuxNs346 x) : P.aux_sym_7508 σ ↔ ∀ i, aeval x (σ i) = 0 :=
  forall_congr' fun i => aeval_iff_of_mvpoly_lem_12 h (hσ i).choose_spec

private theorem aux_eq_lem_6789 (hρ : AuxNs70 ρ) {o} {x y : Fin (r + 1) → L} (ho : ω.auxDef_5983 o x)
    {u : L} (hu : u ≠ 0) (hy : y = u • x) {b} (hb : y b ≠ 0) (a : Fin ω.g) (D : Derivation k L L) :
    ω.aux_sym_42 a o x D = auxDef_5937 ω.M (ω.c a b) (ω.Λ b) b y (fun l => D (y l)) := by
  subst hy
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := ho.2.1
    simp at this
  have hy : ∀ i, aeval (u • x) (ρ i) = 0 := fun i => by
    obtain ⟨e, he⟩ := hρ i
    rw [aeval_eq_of_mvpoly_lem_114 he, ho.2.2 i, mul_zero]
  have hyI : InteriorInternal ω.Λ (u • x) := ⟨o, ho.1, by simp [ho.2.1, hu]⟩
  have hyo : (u • x) o ≠ 0 := by simp [ho.2.1, hu]
  rw [ω.glue L (u • x) _ (of_derivation_aeval_lem_3 (smul_ne_zero hu hx0) hy D) hyI a b o hb hyo]
  have h_step_3470 := ω.aux_sym_931 L x ho.2.2 ⟨o, ho.1, by simp [ho.2.1]⟩ a o (by simp [ho.2.1])
  have hc : ∀ l, aeval (u • x) (ω.c a o l) = u ^ ω.M * aeval x (ω.c a o l) := fun l =>
    aeval_eq_of_mvpoly_lem_114 (ω.homogeneous a o l) u x
  simp only [auxDef_5937, ho.1, Finset.notMem_empty, ite_false, mul_one, ho.2.1, one_pow, div_one] at h_step_3470
  simp only [auxDef_5937, AuxNs3590.aux_sym_42, ho.1, Finset.notMem_empty, ite_false, mul_one, hc, Pi.smul_apply, smul_eq_mul,
    Derivation.leibniz, ho.2.1]
  rw [eq_div_iff (pow_ne_zero _ hu)]
  have key : ∀ l, u ^ ω.M * aeval x (ω.c a o l) * (u * D (x l) + x l * D u) =
      u ^ (ω.M + 1) * (aeval x (ω.c a o l) * D (x l)) + u ^ ω.M * D u * (aeval x (ω.c a o l) * x l) :=
    fun l => by ring
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum, h_step_3470, mul_zero, add_zero]
  ring

theorem eq_of_derivation_lem_205 (hρ : AuxNs70 ρ) {P : ω.AuxStruct13 L} {x y o o'} (hx : P.AuxNs346 x) (hy : P.AuxNs346 y)
    (ho : ω.auxDef_5983 o x) (ho' : ω.auxDef_5983 o' y) (a : Fin ω.g) (D : Derivation k L L) :
    ω.aux_sym_42 a o x D = ω.aux_sym_42 a o' y D := by
  obtain ⟨u, hu, hyx⟩ := AuxStruct13.AuxNs346.aux_lem_11091 hx hy
  rw [aux_eq_lem_6789 hρ ho hu hyx (by rw [ho'.2.1]; exact one_ne_zero)]
  simp [auxDef_5937, AuxNs3590.aux_sym_42, ho'.1, ho'.2.1]

theorem aeval_sum_mem_of_derivation_lem (hρ : AuxNs70 ρ) {o} {x : Fin (r + 1) → L} (ho : ω.auxDef_5983 o x) {b} (hb : x b ≠ 0)
    (a : Fin ω.g) (D : Derivation k L L) : ω.aux_sym_42 a o x D =
      ∑ l, aeval (fun j => x j / x b) (ω.c a b l) *
        (if l ∈ ω.Λ b then D (x l / x b) / (x l / x b) else D (x l / x b)) := by
  rw [aux_eq_lem_6789 hρ ho (inv_ne_zero hb) (y := fun j => x j / x b) (b := b)
    (funext fun j => by simp [div_eq_inv_mul]) (by simp [hb])]
  simp only [auxDef_5937, div_self hb, one_pow, div_one]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

def AuxStruct13.AuxNs3351 (E : Type) [Field E] [Algebra E K] [Algebra E L] (P : ω.AuxStruct13 K) (p : ω.AuxStruct13 L) : Prop :=
  ∀ (q : MvPolynomial (Fin (r + 1)) E) (e : ℕ), q.IsHomogeneous e → aeval P.1.rep q = 0 → aeval p.1.rep q = 0

omit [Algebra k E] in
theorem AuxStruct13.mvpoly_aeval_iff_lem_9 [Algebra E K] [Algebra E L] {P : ω.AuxStruct13 K} {p : ω.AuxStruct13 L} {ξ x b} (hP : P.AuxNs346 ξ)
    (hp : p.AuxNs346 x) (hξ : ξ b = 1) (hx : x b = 1) :
    P.AuxNs3351 E p ↔ ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → aeval x q = 0 := by
  constructor
  · intro h q hq
    obtain ⟨q', hq', aux_sym_398⟩ := mvpoly_aeval_eq_lem_117 q b _ le_rfl
    rw [← aux_sym_398 L x hx]
    refine (aeval_iff_of_mvpoly_lem_12 hp hq').1 (h q' _ hq' ((aeval_iff_of_mvpoly_lem_12 hP hq').2 ?_))
    rw [aux_sym_398 K ξ hξ, hq]
  · intro h q e hq h0
    exact (aeval_iff_of_mvpoly_lem_12 hp hq).2 (h q ((aeval_iff_of_mvpoly_lem_12 hP hq).1 h0))

omit [Algebra k E] in
theorem AuxStruct13.AuxNs3351.aux_sym_356 [Algebra E K] [Algebra E L] {P : ω.AuxStruct13 K} {p : ω.AuxStruct13 L} {ξ x b}
    (h : P.AuxNs3351 E p) (hP : P.AuxNs346 ξ) (hp : p.AuxNs346 x) (hx : x b ≠ 0) : ξ b ≠ 0 := by
  intro hξ
  have := (aeval_iff_of_mvpoly_lem_12 hp (isHomogeneous_X E b)).1
    (h (X b) 1 (isHomogeneous_X E b) ((aeval_iff_of_mvpoly_lem_12 hP (isHomogeneous_X E b)).2 (by simp [hξ])))
  exact hx (by simpa using this)

theorem AuxStruct13.exists_of_alg_hom_lem_11 (hρ : AuxNs70 ρ) (f : L →ₐ[k] L') {P : ω.AuxStruct13 L} {x} (h : P.AuxNs346 x) :
    ∃ Q : ω.AuxStruct13 L', Q.AuxNs346 fun l => f (x l) := by
  refine AuxStruct13.aux_sym_4080 hρ (fun i => ?_) ?_
  · rw [aeval_eq_of_mvpoly_alg_hom_lem_5, AuxStruct13.AuxNs346.aeval_lem_2 hρ h i, map_zero]
  · obtain ⟨o, ho, h0⟩ := AuxStruct13.AuxNs346.aux_lem_175 h
    exact ⟨o, ho, (map_ne_zero f).2 h0⟩

def AuxStruct13.aux_sym_7565 (hρ : AuxNs70 ρ) (P : ω.AuxStruct13 L) : Fin (r + 1) :=
  Classical.choose (AuxStruct13.aux_exists_lem_557 hρ P)

def AuxStruct13.auxDef_942 (hρ : AuxNs70 ρ) (P : ω.AuxStruct13 L) :
    Fin (r + 1) → L :=
  Classical.choose (Classical.choose_spec (AuxStruct13.aux_exists_lem_557 hρ P))

theorem AuxStruct13.aux_lem_15570 (hρ : AuxNs70 ρ) (P : ω.AuxStruct13 L) :
    ω.auxDef_5983 (P.aux_sym_7565 hρ) (P.auxDef_942 hρ) ∧ P.AuxNs346 (P.auxDef_942 hρ) :=
  Classical.choose_spec (Classical.choose_spec (AuxStruct13.aux_exists_lem_557 hρ P))

namespace AuxNs4382
variable (G : ω.AuxNs4382) (hρ : AuxNs70 ρ)

def algHomDef_244 (hρ : AuxNs70 ρ) (f : L →ₐ[k] L') (P : G.AuxStruct13 L) : G.AuxStruct13 L' :=
  Classical.choose (AuxStruct13.exists_of_alg_hom_lem_11 hρ f (AuxStruct13.aux_lem_21389 P))

theorem of_alg_hom_lem_125 (hρ : AuxNs70 ρ) (f : L →ₐ[k] L') {P : G.AuxStruct13 L} {x} (h : P.AuxNs346 x) :
    (algHomDef_244 G hρ f P).AuxNs346 fun l => f (x l) := by
  obtain ⟨u, hu, rfl⟩ := AuxStruct13.AuxNs346.aux_lem_11091 (AuxStruct13.aux_lem_21389 P) h
  have := AuxStruct13.AuxNs346.smul (Classical.choose_spec (AuxStruct13.exists_of_alg_hom_lem_11 hρ f (AuxStruct13.aux_lem_21389 P)))
    ((map_ne_zero f).2 hu)
  have h_step_55675 : (fun l => f ((u • P.1.rep) l)) = f u • fun l => f (P.1.rep l) := by
    funext l
    simp
  rw [h_step_55675]
  exact this

theorem eq_of_alg_hom_lem_9 (hρ : AuxNs70 ρ) (f : L →ₐ[k] L') (P Q : G.AuxStruct13 L) :
    algHomDef_244 G hρ f (P - Q) = algHomDef_244 G hρ f P - algHomDef_244 G hρ f Q := by
  obtain ⟨j, l, hjl⟩ := G.complete L P Q _ _ (AuxStruct13.aux_lem_21389 P) (AuxStruct13.aux_lem_21389 Q)
  have h1 := of_alg_hom_lem_125 G hρ f (G.sound L P Q _ _ (AuxStruct13.aux_lem_21389 P) (AuxStruct13.aux_lem_21389 Q) j l hjl)
  have aux_sym_8036 : aeval (Sum.elim (fun l => f (P.1.rep l)) fun l => f (Q.1.rep l)) (G.law j l) ≠ 0 := by
    rw [aeval_eq_of_mvpoly_alg_hom_lem_19]
    exact (map_ne_zero f).2 hjl
  have h2 := G.sound L' (algHomDef_244 G hρ f P) (algHomDef_244 G hρ f Q) _ _ (of_alg_hom_lem_125 G hρ f (AuxStruct13.aux_lem_21389 P))
    (of_alg_hom_lem_125 G hρ f (AuxStruct13.aux_lem_21389 Q)) j l aux_sym_8036
  simp only [aeval_eq_of_mvpoly_alg_hom_lem_19] at h2
  exact AuxStruct13.AuxNs346.ext h1 h2


def map (hρ : AuxNs70 ρ) (f : L →ₐ[k] L') : G.AuxStruct13 L →+ G.AuxStruct13 L' :=
  AddMonoidHom.ofMapSub (G.algHomDef_244 hρ f) (G.eq_of_alg_hom_lem_9 hρ f)
theorem aux_lem_17408 (f : L →ₐ[k] L') {P : G.AuxStruct13 L} {x} (h : P.AuxNs346 x) : (G.map hρ f P).AuxNs346 fun l => f (x l) :=
  of_alg_hom_lem_125 G hρ f h
theorem aux_eq_lem_195 (f : L →ₐ[k] L') (f' : L' →ₐ[k] L'') (P : G.AuxStruct13 L) :
    G.map hρ f' (G.map hρ f P) = G.map hρ (f'.comp f) P :=
  AuxStruct13.AuxNs346.ext (aux_lem_17408 G hρ f' (aux_lem_17408 G hρ f (AuxStruct13.aux_lem_21389 P))) (aux_lem_17408 G hρ (f'.comp f) (AuxStruct13.aux_lem_21389 P))
theorem aux_lem_266 (f : L →ₐ[k] L') : Function.Injective (G.map hρ f) := by
  intro P Q hPQ
  have hinj : Function.Injective f := f.toRingHom.injective
  have h1 := aux_lem_17408 G hρ f (AuxStruct13.aux_lem_21389 P)
  have h2 := aux_lem_17408 G hρ f (AuxStruct13.aux_lem_21389 Q)
  rw [hPQ] at h1
  obtain ⟨u, hu, hu'⟩ := AuxStruct13.AuxNs346.aux_lem_11091 h2 h1
  obtain ⟨o, -, ho⟩ := AuxStruct13.AuxNs346.aux_lem_175 (AuxStruct13.aux_lem_21389 Q)
  have hfo : f (Q.1.rep o) ≠ 0 := (map_ne_zero f).2 ho
  have hc : P.1.rep = (P.1.rep o / Q.1.rep o) • Q.1.rep := funext fun l => by
    rw [Pi.smul_apply, smul_eq_mul]
    apply hinj
    have e1 := congrFun hu' l
    have e2 := congrFun hu' o
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
    rw [map_mul, map_div₀, e1, e2, mul_div_cancel_right₀ _ hfo]
  have hc0 : P.1.rep o / Q.1.rep o ≠ 0 := fun h0 => P.1.rep_nonzero (by rw [hc, h0, zero_smul])
  exact AuxStruct13.AuxNs346.ext (by rw [← hc]; exact AuxStruct13.aux_lem_21389 P) (AuxStruct13.AuxNs346.smul (AuxStruct13.aux_lem_21389 Q) hc0)
theorem aux_iff_lem_36 (f : L →ₐ[k] L') {P : G.AuxStruct13 L'} {x b} (h : P.AuxNs346 x) (hb : x b = 1) :
    P ∈ (G.map hρ f).range ↔ ∀ l, x l ∈ f.range := by
  have hinj : Function.Injective f := f.toRingHom.injective
  constructor
  · rintro ⟨Q, rfl⟩ l
    obtain ⟨u, hu, hx⟩ := AuxStruct13.AuxNs346.aux_lem_11091 (aux_lem_17408 G hρ f (AuxStruct13.aux_lem_21389 Q)) h
    have e1 := congrFun hx l
    have e2 := congrFun hx b
    simp only [Pi.smul_apply, smul_eq_mul, hb] at e1 e2
    have hfb : f (Q.1.rep b) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at e2
      exact one_ne_zero e2
    refine ⟨Q.1.rep l / Q.1.rep b, ?_⟩
    change f (Q.1.rep l / Q.1.rep b) = x l
    rw [map_div₀, e1, div_eq_iff hfb]
    linear_combination (f (Q.1.rep l)) * e2
  · intro hr
    choose w hw using hr
    have hxw : (fun l => f (w l)) = x := funext hw
    obtain ⟨Q, hQ⟩ := AuxStruct13.aux_sym_4080 (ω := ω) hρ (x := w)
      (fun i => hinj (by rw [← aeval_eq_of_mvpoly_alg_hom_lem_5, hxw, AuxStruct13.AuxNs346.aeval_lem_2 hρ h i, map_zero]))
      (by
        obtain ⟨o, ho, h0⟩ := AuxStruct13.AuxNs346.aux_lem_175 h
        exact ⟨o, ho, fun h1 => h0 (by rw [← hw o, h1, map_zero])⟩)
    exact ⟨Q, AuxStruct13.AuxNs346.ext (aux_lem_17408 G hρ f hQ) (by rw [hxw]; exact h)⟩

def aux_sym_198 (hρ : AuxNs70 ρ) (a : Fin ω.g) (D : Derivation k L L) : G.AuxStruct13 L →+ L :=
  AddMonoidHom.ofMapSub (fun P => ω.aux_sym_42 a (P.aux_sym_7565 hρ) (P.auxDef_942 hρ) D) fun P Q =>
    G.invariant L P Q _ _ _ _ _ _ (P.aux_lem_15570 hρ).2 (Q.aux_lem_15570 hρ).2
      ((P - Q).aux_lem_15570 hρ).2 (P.aux_lem_15570 hρ).1 (Q.aux_lem_15570 hρ).1
      ((P - Q).aux_lem_15570 hρ).1 a D
theorem aux_lem_11449 (a : Fin ω.g) (D : Derivation k L L) {P : G.AuxStruct13 L} {o x} (h : P.AuxNs346 x) (ho : ω.auxDef_5983 o x) :
    G.aux_sym_198 hρ a D P = ω.aux_sym_42 a o x D :=
  eq_of_derivation_lem_205 hρ (P.aux_lem_15570 hρ).2 h (P.aux_lem_15570 hρ).1 ho a D
theorem aux_lem_3786 (f : L →ₐ[k] L') (a : Fin ω.g) (D : Derivation k L L) (D' : Derivation k L' L')
    (h : ∀ t, D' (f t) = f (D t)) (P : G.AuxStruct13 L) : G.aux_sym_198 hρ a D' (G.map hρ f P) = f (G.aux_sym_198 hρ a D P) := by
  obtain ⟨o, x, ho, hx⟩ := AuxStruct13.aux_exists_lem_557 hρ P
  have hfo : ω.auxDef_5983 o fun l => f (x l) :=
    ⟨ho.1, show f (x o) = 1 by rw [ho.2.1, map_one], fun i => by rw [aeval_eq_of_mvpoly_alg_hom_lem_5, ho.2.2 i, map_zero]⟩
  rw [aux_lem_11449 G hρ a D' (aux_lem_17408 G hρ f hx) hfo, aux_lem_11449 G hρ a D hx ho]
  simp only [AuxNs3590.aux_sym_42, h, aeval_eq_of_mvpoly_alg_hom_lem_5, map_sum, map_mul]

theorem exists_of_alg_hom_lem_9 {A : Type} [CommRing A] [Algebra k A] (i : A →ₐ[k] K) (hi : Function.Injective i)
    (φ : A →ₐ[k] L) {P Q : G.AuxStruct13 K} {p q : G.AuxStruct13 L} (x y : Fin (r + 1) → A) (hP : P.AuxNs346 fun l => i (x l))
    (hQ : Q.AuxNs346 fun l => i (y l)) (hp : p.AuxNs346 fun l => φ (x l)) (hq : q.AuxNs346 fun l => φ (y l)) :
    ∃ z : Fin (r + 1) → A, (P - Q).AuxNs346 (fun l => i (z l)) ∧ (p - q).AuxNs346 fun l => φ (z l) := by
  obtain ⟨j, l, hjl⟩ := G.complete L p q _ _ hp hq
  refine ⟨fun l => aeval (Sum.elim x y) (G.law j l), ?_, ?_⟩
  · have aux_sym_8036 : aeval (Sum.elim (fun l => i (x l)) fun l => i (y l)) (G.law j l) ≠ 0 := by
      rw [aeval_eq_of_mvpoly_alg_hom_lem_19]
      intro h0
      apply hjl
      rw [aeval_eq_of_mvpoly_alg_hom_lem_19, (map_eq_zero_iff i hi).1 h0, map_zero]
    have := G.sound K P Q _ _ hP hQ j l aux_sym_8036
    simp only [aeval_eq_of_mvpoly_alg_hom_lem_19] at this
    exact this
  · have := G.sound L p q _ _ hp hq j l hjl
    simp only [aeval_eq_of_mvpoly_alg_hom_lem_19] at this
    exact this

private theorem aeval_of_mvpoly_lem_41 {T : Type} [CommRing T] [Algebra k T] [Algebra E T] [IsScalarTower k E T]
    (t : Fin (r + 1) → T) (c : Fin (r + 1) → E) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval t (aeval (Sum.elim X fun m => C (c m)) p : MvPolynomial (Fin (r + 1)) E) =
      aeval (Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m)) p := by
  have := aeval_eq_of_mvpoly_alg_hom_lem_5 ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
    (Sum.elim X fun m => C (c m)) p
  have h_step_55675 : (fun l => ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
      (Sum.elim X (fun m => C (c m)) l)) = Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m) := by
    funext s
    cases s <;> simp
  rw [h_step_55675, AlgHom.restrictScalars_apply] at this
  exact this.symm

theorem aux_lem_16721 [Algebra E K] [Algebra E L] [IsScalarTower k E K] [IsScalarTower k E L] {P : G.AuxStruct13 K}
    {p : G.AuxStruct13 L} (h : P.AuxNs3351 E p) (c : G.AuxStruct13 E) :
    (P - G.map hρ (IsScalarTower.toAlgHom k E K) c).AuxNs3351 E (p - G.map hρ (IsScalarTower.toAlgHom k E L) c) := by
  have h_step_55273 := aux_lem_17408 G hρ (IsScalarTower.toAlgHom k E K) (AuxStruct13.aux_lem_21389 c)
  have aux_sym_10160 := aux_lem_17408 G hρ (IsScalarTower.toAlgHom k E L) (AuxStruct13.aux_lem_21389 c)
  obtain ⟨b, x, ⟨-, hxb, -⟩, hpx⟩ := AuxStruct13.aux_exists_lem_557 hρ p
  have hPb : P.1.rep b ≠ 0 :=
    AuxStruct13.AuxNs3351.aux_sym_356 h (AuxStruct13.aux_lem_21389 P) hpx (by rw [hxb]; exact one_ne_zero)
  have h_step_39708 : P.AuxNs346 ((P.1.rep b)⁻¹ • P.1.rep) := AuxStruct13.AuxNs346.smul (AuxStruct13.aux_lem_21389 P) (inv_ne_zero hPb)
  have hS := (AuxStruct13.mvpoly_aeval_iff_lem_9 h_step_39708 hpx (by simp [hPb]) hxb).1 h
  obtain ⟨j, aux_sym_7933, hjl⟩ := G.complete L p _ _ _ hpx aux_sym_10160
  have aux_sym_8036 : aeval (Sum.elim ((P.1.rep b)⁻¹ • P.1.rep)
      fun m => IsScalarTower.toAlgHom k E K (c.1.rep m)) (G.law j aux_sym_7933) ≠ 0 := by
    rw [← aeval_of_mvpoly_lem_41]
    intro h0
    exact hjl (by rw [← aeval_of_mvpoly_lem_41]; exact hS _ h0)
  have hPz := G.sound K P _ _ _ h_step_39708 h_step_55273 j aux_sym_7933 aux_sym_8036
  have hpz := G.sound L p _ _ _ hpx aux_sym_10160 j aux_sym_7933 hjl
  intro q e hq h0
  have h_step_51736 := (aeval_iff_of_mvpoly_lem_12 hPz hq).1 h0
  refine (aeval_iff_of_mvpoly_lem_12 hpz hq).2 ?_
  have := hS (bind₁ (fun l => (aeval (Sum.elim X fun m => C (c.1.rep m)) (G.law j l) :
    MvPolynomial (Fin (r + 1)) E)) q) (by rw [aeval_bind₁]; simpa only [aeval_of_mvpoly_lem_41] using h_step_51736)
  rw [aeval_bind₁] at this
  simpa only [aeval_of_mvpoly_lem_41] using this

end AuxNs4382
end AuxNs3590
end AuxNs3019.AuxNs3294
