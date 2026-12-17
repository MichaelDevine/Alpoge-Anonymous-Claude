module
public import Proofs.NumberField.NumberFieldPlaceMvpoly12
import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open MvPolynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)

private theorem aux_sym_6714 {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (hH : aux_sym_388 e H)
    (hle : e ≤ e') : aux_sym_388 e' H :=
  ⟨hH.1.trans hle, hH.2.trans (Nat.pow_le_pow_right two_pos hle)⟩

private theorem aux_sym_10023 {σ τ : Type} {e : ℕ} {H : MvPolynomial σ ℤ} (hH : aux_sym_388 e H)
    (f : σ → τ) : aux_sym_388 e (rename f H) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h_step_55918, -⟩ := aux_lem_31905 σ τ e e H H
  exact h_step_55918 hH f

private theorem coeff_of_mvpoly_option_lem_2 {σ : Type} {e : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : aux_sym_388 e R) (k : ℕ) : aux_sym_388 e ((optionEquivLeft ℤ σ R).coeff k) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_45595, -⟩ := aux_lem_31905 σ σ e e 0 0
  exact (h_step_45595 R hR).2 k

private theorem aux_lem_1077 {a : ℕ} {G G' : ℕ → ℕ} (hs : AuxNs57 a G G') (g : ℕ) :
    G ((g + 1) ^ 2) ≤ G' g := by
  obtain ⟨⟨hmono, h_step_19720⟩, aux_sym_6565⟩ := hs
  have hle : ∀ b, b ≤ G b := fun b =>
    calc b ≤ a + b + 2 := by omega
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
      _ ≤ G b := h_step_19720 b
  have hsq : (g + 1) ^ 2 ≤ G g :=
    calc (g + 1) ^ 2 ≤ (a + g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
        ((by omega : 2 ≤ a + 10).trans (Nat.le_self_pow two_ne_zero _))
      _ ≤ G g := h_step_19720 g
  have h_step_25556 : ∀ i b, b ≤ G^[i] b := by
    intro i
    induction i with
    | zero => intro b; exact le_rfl
    | succ i ih => intro b; rw [Function.iterate_succ_apply]; exact (hle b).trans (ih _)
  calc G ((g + 1) ^ 2) ≤ G (G g) := hmono hsq
    _ = G^[2] g := rfl
    _ ≤ G^[7] (G^[2] g) := h_step_25556 7 _
    _ = G^[9] g := (Function.iterate_add_apply G 7 2 g).symm
    _ ≤ G' g := aux_sym_6565 g

private theorem alg_hom_eq_of_mvpoly_lem_23 {ι : Type} (q : MvPolynomial ι ℤ) :
    subst (Empty.elim : Empty → ℚ) (rename Sum.inr q) = map (algebraMap ℤ ℚ) q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [subst]
  | add p q hp hq => rw [map_add, map_add, ← hp, ← hq]; simp [subst]
  | mul_X p i hp => rw [map_mul, map_mul, ← hp]; simp [subst]

private theorem aeval_eq_of_mvpoly_lem_219 {τ K : Type} [Field K] [CharZero K] (z : τ → K)
    (f : MvPolynomial (Empty ⊕ τ) ℤ) :
    aeval z (subst (Empty.elim : Empty → ℚ) f) = aeval (Sum.elim Empty.elim z) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    cases i with
    | inl e => exact e.elim
    | inr t => simp only [subst, map_mul] at hp ⊢; rw [hp]; simp

private theorem mvpoly_eq_zero_lem_45 {σ τ : Type} {f : σ → τ} {l : τ} (hl : ∀ s, f s ≠ l)
    (p : MvPolynomial σ ℤ) : pderiv l (rename f p) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨s, -, hs⟩ := Finset.mem_image.mp (vars_rename f p h)
  exact hl s hs

private def aux_sym_4956 {n M : ℕ} (b : Fin (M + 1)) : Option (Fin n) → Fin n ⊕ Fin (M + 1) :=
  fun o => o.elim (Sum.inr b) Sum.inl

private theorem aux_injective_lem_194 {n M : ℕ} (b : Fin (M + 1)) :
    Function.Injective (aux_sym_4956 (n := n) b) := by
  rintro (_ | i) (_ | j) h <;> simp_all [aux_sym_4956]

private def mvpolyOptionDef_12 {n M : ℕ} (R : Fin (M + 1) → MvPolynomial (Option (Fin n)) ℤ) :
    Fin n ⊕ Fin (M + 1) → MvPolynomial (Empty ⊕ (Fin n ⊕ Fin (M + 1))) ℤ :=
  Sum.elim (fun _ => 0) fun b => rename Sum.inr (rename (aux_sym_4956 b) (R b))

private theorem option_eq_lem_17 {K : Type} {n M : ℕ} (x : Fin (M + 1) → K) (T : Fin n → Fin (M + 1))
    (b : Fin (M + 1)) :
    Sum.elim (x ∘ T) x ∘ aux_sym_4956 b = fun o : Option (Fin n) => o.elim (x b) (x ∘ T) := by
  funext o
  cases o <;> rfl

private theorem finset_of_mvpoly_option_lem {K : Type} [Field K] [CharZero K] {n M : ℕ} (x : Fin (M + 1) → K)
    (T : Fin n → Fin (M + 1)) (R : Fin (M + 1) → MvPolynomial (Option (Fin n)) ℤ)
    (h_step_12408 : ∀ b, aeval (fun o : Option (Fin n) => o.elim (x b) (x ∘ T)) (R b) = 0)
    (hR1 : ∀ b, aeval (fun o : Option (Fin n) => o.elim (x b) (x ∘ T)) (pderiv none (R b)) ≠ 0) :
    mvpolyFinsetAevalDef_14 (Finset.univ.map Function.Embedding.inl)
      (fun i => subst (Empty.elim : Empty → ℚ) (mvpolyOptionDef_12 R i)) (Sum.elim (x ∘ T) x) := by
  have aux_sym_7472 : ∀ j : Fin n, (Sum.inl j : Fin n ⊕ Fin (M + 1)) ∈
      Finset.univ.map Function.Embedding.inl :=
    fun j => Finset.mem_map_of_mem _ (Finset.mem_univ j)
  have hout : ∀ b : Fin (M + 1), (Sum.inr b : Fin n ⊕ Fin (M + 1)) ∉
      Finset.univ.map Function.Embedding.inl := by
    intro b hb
    obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hb
    simp at hj
  refine ⟨fun i hi => ?_, fun v aux_sym_6589 hsum => ?_⟩
  · cases i with
    | inl j => exact absurd (aux_sym_7472 j) hi
    | inr b =>
      simp only [mvpolyOptionDef_12, Sum.elim_inr, alg_hom_eq_of_mvpoly_lem_23, aeval_map_algebraMap, aeval_rename,
        option_eq_lem_17]
      exact h_step_12408 b
  · funext l
    cases l with
    | inl j => exact aux_sym_6589 _ (aux_sym_7472 j)
    | inr b =>
      have hb := hsum (Sum.inr b) (hout b)
      simp only [mvpolyOptionDef_12, Sum.elim_inr, alg_hom_eq_of_mvpoly_lem_23, pderiv_map, aeval_map_algebraMap] at hb
      rw [Finset.sum_eq_single (Sum.inr b)] at hb
      · have e : pderiv (Sum.inr b) (rename (aux_sym_4956 b) (R b)) =
            rename (aux_sym_4956 b) (pderiv none (R b)) :=
          pderiv_rename (aux_injective_lem_194 b) none (R b)
        rw [e, aeval_rename, option_eq_lem_17] at hb
        exact (mul_eq_zero.mp hb).resolve_right (hR1 b)
      · intro l _ hl
        cases l with
        | inl j => rw [aux_sym_6589 _ (aux_sym_7472 j), zero_mul]
        | inr c =>
          rw [mvpoly_eq_zero_lem_45, map_zero, mul_zero]
          rintro (_ | i) h
          · exact hl (by simp_all [aux_sym_4956])
          · simp [aux_sym_4956] at h
      · intro h
        exact absurd (Finset.mem_univ _) h

private theorem aeval_eval_of_mvpoly_lem_8 {σ S : Type} [CommRing S] (s : S) (t : σ → S)
    (R : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ R).eval₂ (aeval t).toRingHom s =
      aeval (fun o : Option σ => o.elim s t) R := by
  induction R using MvPolynomial.induction_on with
  | C c => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases i with
    | none => rw [optionEquivLeft_X_none, Polynomial.eval₂_X, aeval_X]; rfl
    | some j =>
      rw [optionEquivLeft_X_some, Polynomial.eval₂_C, aeval_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_X]
      rfl

private theorem of_mvpoly_option_lem_32 {K F : Type} [Field K] [Field F] {n M e : ℕ}
    (x : Fin (M + 1) → K) (y : Fin (M + 1) → F) (T : Fin n → Fin (M + 1))
    (h : MvPolynomial (Fin (M + 1)) ℤ) (R : MvPolynomial (Option (Fin n)) ℤ) (hR : R ≠ 0)
    (h_step_52087 : aux_sym_388 e R) (hrel : aeval (fun o : Option (Fin n) => o.elim (aeval x h) (x ∘ T)) R = 0)
    (hhx : aeval x h ≠ 0) (hy : AuxNs3351 x y) (hhy : aeval y h = 0) :
    aux_sym_6190 e (y ∘ T) := by
  set Q := optionEquivLeft ℤ (Fin n) R with hQ
  have h_step_17208 : Q ≠ 0 := fun h0 =>
    hR ((optionEquivLeft ℤ (Fin n)).injective (h0.trans (map_zero _).symm))
  set k := Q.natTrailingDegree with hk
  obtain ⟨Q', hQ'⟩ : Polynomial.X ^ k ∣ Q :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hc : Q.coeff k = Q'.coeff 0 := by
    have := Polynomial.coeff_mul_X_pow Q' k 0
    rwa [zero_add, mul_comm, ← hQ'] at this
  have h_step_8519 : Q.coeff k ≠ 0 := Polynomial.trailingCoeff_eq_zero.not.mpr h_step_17208
  have h_step_53716 : aux_sym_388 e (Q.coeff k) := coeff_of_mvpoly_option_lem_2 h_step_52087 k
  have hx : Q'.eval₂ (aeval (x ∘ T)).toRingHom (aeval x h) = 0 := by
    have e₁ := aeval_eval_of_mvpoly_lem_8 (aeval x h) (x ∘ T) R
    rw [hrel, ← hQ, hQ', Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at e₁
    exact (mul_eq_zero.mp e₁).resolve_left (pow_ne_zero _ hhx)
  have hf : ∀ {S : Type} [CommRing S] (w : Fin (M + 1) → S),
      aeval w (Q'.eval₂ (rename T).toRingHom h) =
        Q'.eval₂ (aeval (w ∘ T)).toRingHom (aeval w h) := by
    intro S _ w
    have e₂ := Polynomial.hom_eval₂ Q' (rename T).toRingHom (aeval w).toRingHom h
    have e₃ : (aeval w).toRingHom.comp (rename T).toRingHom = (aeval (w ∘ T)).toRingHom :=
      RingHom.ext fun (q : MvPolynomial (Fin n) ℤ) => by simp [aeval_rename]
    rw [e₃] at e₂
    exact e₂
  have hyf := hy _ ((hf x).trans hx)
  rw [hf y, hhy, Polynomial.eval₂_at_zero] at hyf
  exact ⟨Q.coeff k, h_step_8519, h_step_53716, by rw [hc]; exact hyf⟩

private def finsetDef_277 {n m : ℕ}
    (t : (Finset.univ.map (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin m))) : Fin n :=
  (Finset.mem_map.mp t.2).choose

private theorem eq_of_finset_lem_38 {n m : ℕ}
    (t : (Finset.univ.map (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin m))) :
    Sum.inl (finsetDef_277 t) = t.1 :=
  (Finset.mem_map.mp t.2).choose_spec.2

private theorem of_mvpoly_aeval_lem_20 {a : ℕ} {G : ℕ → ℕ} (h_step_31614 : mvpolyOptionAevalDef_15 G)
    (het : AuxNs5243 a G) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (ha : P.M + 1 ≤ a) (h_step_55255 : auxDef_4018 g P T) {F : Type} [Field F] {y : Fin (P.M + 1) → F}
    (hy : AuxNs3351 P.x y) {h : MvPolynomial (Fin (P.M + 1)) ℤ} (hh : aux_sym_388 g h)
    (hhx : aeval P.x h ≠ 0) (hhy : aeval y h = 0) : aux_sym_6190 (G ((g + 1) ^ 2)) (y ∘ T) := by
  choose R hRb h_step_12408 hR1 using (h_step_31614 g P T h_step_55255).1
  have hT : Function.Injective T := h_step_55255.2.1.injective.of_comp
  have hcard : Fintype.card (Fin P.n ⊕ Fin (P.M + 1)) ≤ 2 * a := by
    have := Fintype.card_le_of_injective T hT
    simp only [Fintype.card_sum, Fintype.card_fin] at this ⊢
    omega
  have hg : g ≤ (g + 1) ^ 2 := by nlinarith
  have hρ : ∀ i, aux_sym_388 ((g + 1) ^ 2) (mvpolyOptionDef_12 R i) := by
    rintro (j | b)
    · obtain ⟨-, aux_sym_6647, -⟩ := aux_lem_31905 (Empty ⊕ (Fin P.n ⊕ Fin (P.M + 1))) Empty
        ((g + 1) ^ 2) 0 0 0
      exact aux_sym_6647
    · exact aux_sym_10023 (aux_sym_10023 (hRb b) _) _
  have hh' : aux_sym_388 ((g + 1) ^ 2)
      (rename Sum.inr (rename Sum.inr h) : MvPolynomial (Empty ⊕ (Fin P.n ⊕ Fin (P.M + 1))) ℤ) :=
    aux_sym_10023 (aux_sym_10023 (aux_sym_6714 hh hg) _) _
  obtain ⟨Q, hQb, h_step_17208, h_step_24317⟩ := het ((g + 1) ^ 2) ℚ P.K Empty (Fin P.n ⊕ Fin (P.M + 1))
    Empty.elim (Finset.univ.map Function.Embedding.inl) (mvpolyOptionDef_12 R)
    (rename Sum.inr (rename Sum.inr h)) (Sum.elim (P.x ∘ T) P.x) hcard hρ hh'
    (finset_of_mvpoly_option_lem P.x T R h_step_12408 hR1)
  have hx' : aeval (Sum.elim (P.x ∘ T) P.x)
      (subst (Empty.elim : Empty → ℚ) (rename Sum.inr (rename Sum.inr h))) = aeval P.x h := by
    rw [alg_hom_eq_of_mvpoly_lem_23, aeval_map_algebraMap, aeval_rename]
    rfl
  rw [hx', aeval_eq_of_mvpoly_lem_219] at h_step_24317
  let e : Empty ⊕ Option (Finset.univ.map (Function.Embedding.inl :
      Fin P.n ↪ Fin P.n ⊕ Fin (P.M + 1))) → Option (Fin P.n) :=
    Sum.elim Empty.elim (Option.map finsetDef_277)
  have he : Function.Injective e := by
    rintro (u | _ | t) (u' | _ | t') heq
    · exact u.elim
    · exact u.elim
    · exact u.elim
    · exact u'.elim
    · rfl
    · simp [e] at heq
    · exact u'.elim
    · simp [e] at heq
    · simp only [e, Sum.elim_inr, Option.map_some, Option.some.injEq] at heq
      congr 2
      apply Subtype.ext
      rw [← eq_of_finset_lem_38 t, ← eq_of_finset_lem_38 t', heq]
  have hR : rename e Q ≠ 0 := fun h0 => h_step_17208 (by
    rw [(rename_injective e he) (h0.trans (map_zero _).symm)]
    simp [subst])
  refine of_mvpoly_option_lem_32 P.x y T h (rename e Q) hR (aux_sym_10023 hQb e) ?_ hhx hy hhy
  have hcomp : (fun o : Option (Fin P.n) => o.elim (aeval P.x h) (P.x ∘ T)) ∘ e =
      Sum.elim Empty.elim fun o => o.elim (aeval P.x h) fun t => Sum.elim (P.x ∘ T) P.x t.1 := by
    funext s
    rcases s with u | _ | t
    · exact u.elim
    · rfl
    · change P.x (T (finsetDef_277 t)) = Sum.elim (P.x ∘ T) P.x t.1
      rw [← eq_of_finset_lem_38 t]
      rfl
  rw [aeval_rename, hcomp]
  exact h_step_24317

private theorem aux_lem_593 {K F ι : Type} [Field K] [Field F] (w : ι → K) (w' : ι → F)
    (hrel : AuxNs3351 w w') (S : Set K)
    (hS : ∀ x ∈ S, ∃ a b : MvPolynomial ι ℤ, aeval w' b ≠ 0 ∧ aeval w b * x = aeval w a) :
    ∃ z : AuxStruct13 K F, (∀ x ∈ S, x ∈ z.A) ∧ ∀ l, w l ∈ z.A ∧ z.val (w l) = w' l := by
  let M₀ : Submonoid (MvPolynomial ι ℤ) :=
    { carrier := {p | aeval w' p ≠ 0}
      mul_mem' := fun {p q} hp hq => by
        simp only [Set.mem_ofPred_eq, map_mul] at hp hq ⊢
        exact mul_ne_zero hp hq
      one_mem' := by simp }
  have h_step_7816 : ∀ s : M₀, aeval w' (s : MvPolynomial ι ℤ) ≠ 0 := fun s => s.2
  let ψ : Localization M₀ →+* K := IsLocalization.lift (M := M₀) (S := Localization M₀)
    (g := (aeval w).toRingHom) fun s => Ne.isUnit fun h => h_step_7816 s (hrel _ h)
  let ψ' : Localization M₀ →+* F := IsLocalization.lift (M := M₀) (S := Localization M₀)
    (g := (aeval w').toRingHom) fun s => Ne.isUnit (h_step_7816 s)
  have hψ : ∀ p, ψ (algebraMap (MvPolynomial ι ℤ) (Localization M₀) p) = aeval w p :=
    fun p => IsLocalization.lift_eq _ _
  have hψ' : ∀ p, ψ' (algebraMap (MvPolynomial ι ℤ) (Localization M₀) p) = aeval w' p :=
    fun p => IsLocalization.lift_eq _ _
  have aux_sym_5181 : ∀ x ∈ RingHom.ker ψ, ψ' x = 0 := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    obtain ⟨⟨p, s⟩, e⟩ := IsLocalization.surj M₀ x
    dsimp only at e
    have e₁ := congrArg ψ e
    have e₂ := congrArg ψ' e
    rw [map_mul, hψ, hψ, hx, zero_mul] at e₁
    rw [map_mul, hψ', hψ', hrel p e₁.symm] at e₂
    exact (mul_eq_zero.mp e₂).resolve_right (h_step_7816 s)
  let φ : ψ.range →+* F :=
    (Ideal.Quotient.lift (RingHom.ker ψ) ψ' aux_sym_5181).comp
      (RingHom.quotientKerEquivRange ψ).symm.toRingHom
  have aux_sym_1515 : ∀ x, (AuxStruct13.mk ψ.range φ).val (ψ x) = ψ' x := by
    intro x
    unfold AuxStruct13.val
    split_ifs with hm
    · have e : (RingHom.quotientKerEquivRange ψ).symm ⟨ψ x, hm⟩ =
          Ideal.Quotient.mk (RingHom.ker ψ) x := by
        rw [RingEquiv.symm_apply_eq]
        exact Subtype.ext rfl
      simp only [φ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, e,
        Ideal.Quotient.lift_mk]
    · exact absurd (RingHom.mem_range_self ψ x) hm
  refine ⟨AuxStruct13.mk ψ.range φ, fun x hx => ?_, fun l => ⟨?_, ?_⟩⟩
  · change x ∈ ψ.range
    obtain ⟨a, b, hb, hab⟩ := hS x hx
    have e := congrArg ψ (IsLocalization.mk'_spec (Localization M₀) a (⟨b, hb⟩ : M₀))
    rw [map_mul, hψ, hψ, mul_comm] at e
    have hbw : aeval w b ≠ 0 := fun h => hb (hrel _ h)
    exact RingHom.mem_range.mpr ⟨_, mul_left_cancel₀ hbw (e.trans hab.symm)⟩
  · change w l ∈ ψ.range
    exact RingHom.mem_range.mpr ⟨algebraMap _ _ (X l), by rw [hψ, aeval_X]⟩
  · have e := aux_sym_1515 (algebraMap (MvPolynomial ι ℤ) (Localization M₀) (X l))
    rwa [hψ, hψ', aeval_X, aeval_X] at e

theorem aux_lem_27425 : auxDef_4708 := by
  intro a G G' aux_sym_5024 h_step_31614 het g P T ha h_step_55255 F _ y hy
  by_cases hex : ∃ h : MvPolynomial (Fin (P.M + 1)) ℤ, aux_sym_388 g h ∧ aeval P.x h ≠ 0 ∧ aeval y h = 0
  · obtain ⟨h, hh, hhx, hhy⟩ := hex
    obtain ⟨H, h_step_8519, h_step_53716, h_step_26561⟩ := of_mvpoly_aeval_lem_20 h_step_31614 het ha h_step_55255 hy hh hhx hhy
    exact Or.inl ⟨H, h_step_8519, aux_sym_6714 h_step_53716 (aux_lem_1077 aux_sym_5024 g), h_step_26561⟩
  · simp only [not_exists, not_and] at hex
    obtain ⟨z, h_step_3067, hzx⟩ := aux_lem_593 P.x y hy {f | AuxNs6360 g P.x f}
      fun f ⟨a', b', _, hb', hbx, hab⟩ => ⟨a', b', hex b' hb' hbx, hab⟩
    exact Or.inr ⟨z, fun f hf => h_step_3067 f hf, hzx⟩

end aux_sym_5167.V.AuxNs391
