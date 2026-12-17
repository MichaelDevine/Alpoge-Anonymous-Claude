import Proofs.MvPolynomial.MvpolyMatrixDet184

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs3991

namespace AuxNs3520

variable {σ : Type}

theorem aux_sym_6714 (hL : AuxNs3435) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  (hL σ σ g g' P 0).1 h hP

theorem mvpoly_lem_226 (hL : AuxNs3435) (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

theorem aux_lem_8754 (hL : AuxNs3435) {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (hQ : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, hmul, -⟩ := hL σ σ g g' P Q
  exact hmul hP hQ

theorem aux_lem_9332 (hL : AuxNs3435) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (k : ℕ) :
    aux_sym_388 (k * g) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, aux_sym_5406, -⟩ := hL σ σ g 0 P 0
  exact aux_sym_5406 hP k

theorem prod_of_mvpoly_lem_2 {τ : Type} (hL : AuxNs3435) (t : Finset τ) (F : τ → MvPolynomial σ ℤ)
    {n : ℕ} (ht : t.card ≤ n) (hF : ∀ i ∈ t, aux_sym_388 1 (F i)) : aux_sym_388 n (∏ i ∈ t, F i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, aux_sym_2720, -⟩ := hL σ τ 1 1 0 0
  have h := (aux_sym_2720 t F hF).2
  rw [mul_one] at h
  exact aux_sym_6714 hL ht h

theorem aux_lem_33159 {s r D T y g : ℕ} (h : s + r + D + T ≤ g) :
    D * (s + r) + (T - 2 * y - 1) * (s + r) ≤ (g + 2) ^ 4 := by
  have hT : T - 2 * y - 1 ≤ T := by omega
  calc D * (s + r) + (T - 2 * y - 1) * (s + r) ≤ D * (s + r) + T * (s + r) := by gcongr
    _ = (D + T) * (s + r) := by ring
    _ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)

end AuxNs3520

open AuxNs3520 in
theorem aux_lem_25403 : AuxNs3520 := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 hS j f
  obtain ⟨-, -, hg⟩ := hS
  have hc : aux_sym_388 (s + r) (∏ l, aux_sym_271 (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) l) :=
    prod_of_mvpoly_lem_2 hL Finset.univ _ (by simp) fun l _ => mvpoly_lem_226 hL _
  have hd : aux_sym_388 (s + r)
      (∏ i : Fin (s + r) with j.val ≤ i.val, aux_sym_10066 (γ := 𝓛.γ) (s := s) (r := r) j f (i, i)) :=
    prod_of_mvpoly_lem_2 hL _ _ ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)) fun i _ => by
      simp only [aux_sym_10066, le_refl, ↓reduceIte]
      exact mvpoly_lem_226 hL _
  unfold prodDef_51
  exact aux_sym_6714 hL (aux_lem_33159 (s := s) (r := r) (D := D) (T := T) (y := P.y j) (by omega))
    (aux_lem_8754 hL (aux_lem_9332 hL hc D) (aux_lem_9332 hL hd _))

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 AuxNs3991

theorem aux_lem_22802 : auxDef_13778 := by
  intro s r D W T θ e t g φ _ _ P 𝓛 hF hu hs aux_sym_6778 hra hl hi aux_sym_9899 hcol h_step_9445
  refine ⟨fun j f i => ?_, fun o f => ?_⟩
  · rcases i with ((((_ | l) | l) | ⟨_ | l, i⟩) | _ | q)
    · exact hF _ _ (hu _)
    · exact hF _ _ (hl f l)
    · exact hF _ _ (hi f l)
    · exact hF _ _ (hra j f i)
    · exact hF _ _ (hcol j f l i)
    · exact hF _ _ (hs _)
    · exact hF _ _ (aux_sym_6778 j f q)
  · rcases o with _ | j
    · exact hF _ _ (aux_sym_9899 f)
    · exact hF _ _ (h_step_9445 j f)

end aux_sym_5167.AuxNs1036

end

namespace aux_sym_5167.AuxNs1036

private theorem prod_eq_lem_132 {R ι : Type} [CommRing R] [Fintype ι] (F : ι → R)
    (N : ℕ) (k : ι → ℕ) (hk : ∀ i, k i ≤ N) :
    (∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i = ∏ i, F i ^ N := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, Nat.sub_add_cancel (hk i)]

theorem aux_lem_26404 : prodDef_80 := by
  intro R _ ι _ F N k E a hk hE
  calc E * (a * ∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i
      = a * (E * ((∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i)) := by ring
    _ = a := by rw [prod_eq_lem_132 F N k hk, hE, mul_one]

end aux_sym_5167.AuxNs1036

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 AuxNs3991

namespace AuxNs2951

theorem aux_lem_31534 {s r : ℕ} {φ γ R : Type} [CommRing R] (P : aux_sym_3711 s r φ) (c : γ → R)
    (x : aux_sym_758 s r φ → R) (z : AuxNs117 s r φ R)
    (hν : ∀ l k, z.ν l k = aux_sym_636 c x (aux_sym_7892 l k)) (j : ℕ) (l : Fin s ⊕ Fin r)
    (k : Fin (s + r)) :
    aux_sym_636 c x (P.aux_sym_288 (auxDef_10086 (γ := γ)) j l k) = P.aux_sym_288 z j l k := by
  unfold aux_sym_3711.aux_sym_288
  split_ifs <;> simp [auxDef_10086, hν]

end AuxNs2951

theorem aux_lem_5940 : AuxNs2951 := by
  intro s r φ γ R _ P c x z hν
  refine ⟨AuxNs2951.aux_lem_31534 P c x z hν, fun j => ?_⟩
  rw [detDef_24, RingHom.map_det]
  congr 1
  ext a b
  simp [AuxNs2951.aux_lem_31534 P c x z hν]

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 AuxNs3991
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)

namespace AuxNs4781

variable {s r : ℕ} {φ γ R : Type} [CommRing R]

abbrev aux_sym_195 : (γ ⊕ Fin s) ⊕ Fin r → γ ⊕ aux_sym_758 s r φ :=
  Sum.elim (Sum.elim Sum.inl fun a => .inr (.inl (.inl a))) fun b => .inr (.inl (.inr b))

theorem eq_of_mvpoly_lem (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p + q) = subst c p + subst c q :=
  map_add _ p q

theorem eq_of_mvpoly_lem_2 (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p * q) = subst c p * subst c q :=
  map_mul _ p q

theorem eval_lem_30 (c : γ → R) (x : aux_sym_758 s r φ → R) (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => aux_sym_636 c x (aux_sym_271 l)) (subst c P) =
      aux_sym_636 c x (rename aux_sym_195 (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst, aux_sym_636]
  | add p q hp hq => simp only [eq_of_mvpoly_lem, map_add, hp, hq]
  | mul_X p v hp =>
    simp only [eq_of_mvpoly_lem_2, map_mul, hp]
    congr 1
    rcases v with g | l | l <;> simp [subst, aux_sym_636, aux_sym_271, aux_sym_195]

theorem mvpoly_eval_lem_24 (c : γ → R) (x : aux_sym_758 s r φ → R) (j : Fin r)
    (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => aux_sym_636 c x (aux_sym_271 l)) (pderiv (Sum.inr j) (subst c P)) =
      aux_sym_636 c x (rename aux_sym_195 (pderiv (Sum.inr j)
        (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P))) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [eq_of_mvpoly_lem, map_add, hp, hq]
  | mul_X p v hp =>
    have hX : eval (fun l => aux_sym_636 c x (aux_sym_271 l)) (pderiv (Sum.inr j) (subst c (X v))) =
        aux_sym_636 c x (rename aux_sym_195 (pderiv (Sum.inr j)
          (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm (X v)))) := by
      rcases v with g | l | l <;> simp [subst, aux_sym_636, aux_sym_271, aux_sym_195, pderiv_X, Pi.single_apply]
    simp only [eq_of_mvpoly_lem_2, map_mul, pderiv_mul, map_add, hp, hX, eval_lem_30]

end AuxNs4781

open AuxNs4781 in
theorem aux_lem_17756 : AuxNs4781 := by
  intro s r φ R _ 𝓛 c x
  simp only [aux_sym_343, auxDef_3176]
  rw [RingHom.map_det, AlgHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  exact mvpoly_eval_lem_24 c x j (𝓛.ρ i)

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 AuxNs3991
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)

namespace AuxNs649

variable {s r : ℕ} {φ γ R : Type} [CommRing R]

theorem eval_lem_30 (c : γ → R) (x : aux_sym_758 s r φ → R) (w : Fin s ⊕ Fin r → R)
    (hw : ∀ l, w l = aux_sym_636 c x (aux_sym_271 (γ := γ) (φ := φ) l))
    (Q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval w (subst c Q) = aux_sym_636 c x (rename (Sum.map id Sum.inl) Q) := by
  have h : (eval w).comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom =
      (aux_sym_636 c x).comp (rename (R := ℤ)
          (Sum.map id (Sum.inl : Fin s ⊕ Fin r → aux_sym_758 s r φ))).toRingHom :=
    MvPolynomial.ringHom_ext (fun a => by simp [aux_sym_636]) fun i => by
      rcases i with g | l
      · simp [aux_sym_636]
      · simp [hw l, aux_sym_271, aux_sym_636]
  exact RingHom.congr_fun h Q

theorem mvpoly_lem_166 [DecidableEq (γ ⊕ (Fin s ⊕ Fin r))] [DecidableEq (Fin s ⊕ Fin r)]
    (c : γ → R) (l : Fin s ⊕ Fin r) (i : γ ⊕ (Fin s ⊕ Fin r)) :
    pderiv l (subst c (X i : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ)) =
      subst c (pderiv (Sum.inr l) (X i)) := by
  rcases i with g | m
  · simp [subst, pderiv_X]
  · by_cases h : m = l
    · subst h; simp [subst, pderiv_X]
    · simp [subst, pderiv_X, h]

theorem mvpoly_lem_10 [DecidableEq (γ ⊕ (Fin s ⊕ Fin r))] [DecidableEq (Fin s ⊕ Fin r)]
    (c : γ → R) (l : Fin s ⊕ Fin r) (Q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    pderiv l (subst c Q) = subst c (pderiv (Sum.inr l) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq =>
    simp only [subst] at hp hq ⊢
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX := mvpoly_lem_166 c l i
    simp only [subst] at hp hX ⊢
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, hp, hX]

end AuxNs649

open AuxNs649 in
theorem aux_lem_5807 : AuxNs649 := by
  intro s r φ R _ 𝓛 c x z hx hν i
  classical
  rcases i with ⟨i, _ | a⟩
  · exact eval_lem_30 c x z.x hx (𝓛.ρ i)
  · simp only [aux_decl_31, mvpolyDef_61, Option.elim, map_sum, map_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hx, hν, mvpoly_lem_10, eval_lem_30 c x z.x hx]

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V AuxNs3991

namespace AuxNs3736

variable {s r : ℕ} {φ : Type} [Fintype φ] [DecidableEq φ]

theorem prod_eq_lem_85 {α : Type} [CommMonoid α] (F : auxDef_14162 s r φ → α) (a : auxDef_14162 s r φ)
    (n : ℕ) : ∏ x, F x ^ aux_sym_227 a n x = F a ^ n := by
  simp [aux_sym_227, pow_ite]

theorem prod_eq_lem_106 {α : Type} [CommMonoid α] (P : aux_sym_3711 s r φ) (j : Fin (s + 1)) (f : φ)
    (F : auxDef_14162 s r φ → α) :
    ∏ x, F x ^ sumDef_190 P j f x = F (auxDef_10874 (P.shape f).real) * ∏ i, F (auxDef_11704 j f i) := by
  simp only [sumDef_190, Pi.add_apply, Finset.sum_apply, pow_add, Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum, prod_eq_lem_85]
  rw [Finset.prod_comm]
  simp only [prod_eq_lem_85, pow_one]

omit [Fintype φ] in
theorem aux_le_lem_406 (P : aux_sym_3711 s r φ) (j : Fin (s + 1)) (f : φ) (x : auxDef_14162 s r φ) :
    sumDef_190 P j f x ≤ 1 + (s + r) := by
  have h1 : ∀ a : auxDef_14162 s r φ, aux_sym_227 a 1 x ≤ 1 := fun a => by
    unfold aux_sym_227; split_ifs <;> simp
  simp only [sumDef_190, Pi.add_apply, Finset.sum_apply]
  calc _ ≤ 1 + ∑ _i : Fin (s + r), 1 := add_le_add (h1 _) (Finset.sum_le_sum fun i _ => h1 _)
    _ = 1 + (s + r) := by simp

end AuxNs3736

open AuxNs3736 in
theorem aux_lem_24172 : AuxNs3736 := by
  intro h_step_14418 h_step_34781 s r D W T θ e t g φ _ _ P 𝓛 h_step_10179 R _ c x E hden
  dsimp only
  intro f j
  refine ⟨fun hk i => ?_, fun q hq => ?_, fun l k => ?_⟩
  · have hk' : (P.shape f).kind ≠ 1 := hk
    show E * aux_sym_636 c x (aux_decl_9 P 𝓛 g 0 (aux_sym_931 P j f i)) = 0
    simp [aux_decl_9, aux_sym_931, hk']
  · show aux_sym_636 c x (aux_sym_10066 j f q) = 0
    simp [aux_sym_10066, not_le.mpr hq]
  set F : auxDef_14162 s r φ → R := fun i => aux_sym_636 c x (auxDef_3914 P 𝓛 i)
  have hE : E * ∏ i, F i ^ aux_sym_203 g = 1 := by
    rw [← hden, mul_comm]
    simp [aux_decl_360, F, map_prod, map_pow]
  have hsr : s + r ≤ g := by obtain ⟨-, -, h⟩ := h_step_10179; omega
  have hk : ∀ i, sumDef_190 P j f i ≤ aux_sym_203 g := fun i =>
    (aux_le_lem_406 P j f i).trans (by unfold aux_sym_203; nlinarith)
  have hfr : ∀ (k : auxDef_14162 s r φ → ℕ) a,
      aux_sym_636 c x (aux_decl_9 P 𝓛 g k a) = aux_sym_636 c x a * ∏ i, F i ^ (aux_sym_203 g - k i) := by
    intro k a
    simp only [aux_decl_9, map_mul, map_prod, map_pow, F]
  set B : Matrix (Fin (s + r)) (Fin (s + r)) R := (matrixDef_215 𝓛 j f).map (aux_sym_636 c x)
  set M := (matrixDef_128 P 𝓛 j f).map (aux_sym_636 c x)
  have aux_sym_6395 : B.det = ∏ i, B i i := Matrix.det_of_isUpperTriangular fun i k hki => by
    show aux_sym_636 c x (aux_sym_10066 j f (i, k)) = 0
    have hki' : ¬ i ≤ k := not_le.mpr hki
    simp [aux_sym_10066, hki']
  have h_step_33510 : ∏ i, F i ^ sumDef_190 P j f i = aux_sym_636 c x (aux_sym_4795 (P.shape f).real) * B.det := by
    rw [prod_eq_lem_106, aux_sym_6395]; rfl
  set w := E * ∏ i, F i ^ (aux_sym_203 g - sumDef_190 P j f i) with hw
  have hwu : w * (aux_sym_636 c x (aux_sym_4795 (P.shape f).real) * B.det) = 1 := by
    have := h_step_14418 R (auxDef_14162 s r φ) F (aux_sym_203 g) (sumDef_190 P j f) E 1 hk hE
    rwa [one_mul, h_step_33510] at this
  have h_step_5088 : (matrixDef_128 P 𝓛 j f * (matrixDef_215 𝓛 j f).adjugate).map (aux_sym_636 c x) =
      M * B.adjugate := by
    rw [Matrix.map_mul]
    congr 1
    exact RingHom.map_adjugate (aux_sym_636 c x) _
  have hcol : ∀ i, aux_sym_636 c x (matrixProdDef_4 P 𝓛 j f l i) =
      (M * B.adjugate) l i - ((P.shape f).e l : R) * aux_sym_636 c x (aux_sym_931 P j f i) * B.det := by
    intro i
    rw [matrixProdDef_4, map_sub, map_mul, map_mul, map_intCast, map_prod, aux_sym_6395, ← h_step_5088]
    rfl
  have hY : ∀ i, E * aux_sym_636 c x (aux_decl_9 P 𝓛 g (sumDef_190 P j f) (matrixProdDef_4 P 𝓛 j f l i)) =
      w * aux_sym_636 c x (matrixProdDef_4 P 𝓛 j f l i) := by
    intro i; rw [hfr, hw]; ring
  have h_step_3470 : ∀ i, E * aux_sym_636 c x (aux_decl_9 P 𝓛 g 0 (aux_sym_931 P j f i)) =
      aux_sym_636 c x (aux_sym_931 P j f i) := by
    intro i
    have := h_step_14418 R (auxDef_14162 s r φ) F (aux_sym_203 g) 0 E (aux_sym_636 c x (aux_sym_931 P j f i))
      (fun _ => Nat.zero_le _) hE
    simpa [hfr] using this
  have h_step_45139 : M l k = aux_sym_636 c x (aux_sym_4795 (P.shape f).real) * aux_sym_636 c x (size (P.shape f).real) ^
      P.σ j k * P.aux_sym_288 (auxDef_7563 P 𝓛 D W T e t g c x E) j l k := by
    show aux_sym_636 c x (matrixDef_128 P 𝓛 j f l k) = _
    simp only [matrixDef_128, map_mul, map_pow]
    rw [(h_step_34781 s r φ 𝓛.γ R P c x (auxDef_7563 P 𝓛 D W T e t g c x E) fun _ _ => rfl).1]
  show aux_sym_636 c x (aux_sym_4795 (P.shape f).real) * aux_sym_636 c x (size (P.shape f).real) ^ P.σ j k *
      P.aux_sym_288 (auxDef_7563 P 𝓛 D W T e t g c x E) j l k =
    ∑ i, (aux_sym_636 c x (aux_sym_4795 (P.shape f).real) *
      (E * aux_sym_636 c x (aux_decl_9 P 𝓛 g (sumDef_190 P j f) (matrixProdDef_4 P 𝓛 j f l i))) +
      ((P.shape f).e l : R) * (E * aux_sym_636 c x (aux_decl_9 P 𝓛 g 0 (aux_sym_931 P j f i)))) * B i k
  simp only [hY, h_step_3470, hcol, ← h_step_45139]
  have key : ∀ i, (aux_sym_636 c x (aux_sym_4795 (P.shape f).real) * (w * ((M * B.adjugate) l i -
      ((P.shape f).e l : R) * aux_sym_636 c x (aux_sym_931 P j f i) * B.det)) +
      ((P.shape f).e l : R) * aux_sym_636 c x (aux_sym_931 P j f i)) * B i k =
      aux_sym_636 c x (aux_sym_4795 (P.shape f).real) * w * ((M * B.adjugate) l i * B i k) := fun i => by
    linear_combination (-(((P.shape f).e l : R) * aux_sym_636 c x (aux_sym_931 P j f i) * B i k)) * hwu
  rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum, ← Matrix.mul_apply,
    Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
    smul_eq_mul]
  linear_combination (-(M l k)) * hwu

end aux_sym_5167.AuxNs1036

end
