import Proofs.MvPolynomial.MvpolyMatrixDet185

noncomputable section
namespace aux_sym_5167.AuxNs108.AuxNs400
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.One
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open Fintype (card)
open aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207
variable {F : Type} [Field F]

namespace AuxNs4281

theorem aux_sym_6714 (hB : AuxNs3435) {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P := (hB ι ι g g' P P).1 h hP

theorem mvpoly_lem_226 (hB : AuxNs3435) {ι : Type} (i : ι) : aux_sym_388 1 (X i : MvPolynomial ι ℤ) :=
  (hB ι ι 0 0 0 0).2.2.1 i

theorem mvpoly_lem_83 (hB : AuxNs3435) {ι : Type} (g : ℕ) : aux_sym_388 g (0 : MvPolynomial ι ℤ) :=
  (hB ι ι g g 0 0).2.1

theorem aux_sym_413 (hB : AuxNs3435) {ι : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial ι ℤ) := by
  simpa using (hB ι ι g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem aux_lem_16499 (hB : AuxNs3435) {ι : Type} {g : ℕ} {P : MvPolynomial ι ℤ}
    (hP : aux_sym_388 g P) :
    aux_sym_388 g (-P) := (hB ι ι g g P P).2.2.2.2.1 hP

theorem aux_lem_33424 (hB : AuxNs3435) {ι : Type} {g : ℕ} {P Q : MvPolynomial ι ℤ}
    (hP : aux_sym_388 g P)
    (hQ : aux_sym_388 g Q) : aux_sym_388 (g + 1) (P + Q) := (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ

theorem mvpoly_lem_307 (hB : AuxNs3435) {ι : Type} [DecidableEq ι] {g : ℕ} {P : MvPolynomial ι ℤ}
    (hP : aux_sym_388 g P) (i : ι) : aux_sym_388 (2 * g) (pderiv i P) := by
  convert (hB ι ι g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem aux_sym_10023 (hB : AuxNs3435) {ι τ : Type} {g : ℕ} {P : MvPolynomial ι ℤ} (f : ι → τ)
    (hP : aux_sym_388 g P) : aux_sym_388 g (rename f P) := (hB ι τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem det_of_mvpoly_matrix_lem_9 (hB : AuxNs3435) {ι τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial ι ℤ)) (h : ∀ i j, aux_sym_388 g (M i j)) :
    aux_sym_388 (card τ * (g + card τ)) M.det := (hB ι τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem coeff_of_mvpoly_lem_10 (hB : AuxNs3435) {ι τ : Type} {g : ℕ} (R : MvPolynomial (ι ⊕ τ) ℤ)
    (hR : aux_sym_388 g R)
    (a : ι →₀ ℕ) : aux_sym_388 g ((sumAlgEquiv ℤ ι τ R).coeff a) :=
        (hB ι τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hR a

theorem aux_le_lem_3338 {N g W D l' : ℕ} : g ≤ auxDef_4920 N g W D l' := by
  unfold auxDef_4920 auxDef_621
  have : g ≤ (N + 1) * (2 * g + N + 2) := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  omega

theorem aux_le_lem_6606 {N g W D l' a : ℕ} (ha : a ≤ N) : a * (2 * g + a) + 2 ≤
    auxDef_4920 N g W D l' := by
  unfold auxDef_4920 auxDef_621
  have : a * (2 * g + a) ≤ (N + 1) * (2 * g + N + 2) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem aeval_eq_of_mvpoly_lem_60 {γ ι S : Type} [CommRing S] (c : γ → S) (y : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aux_sym_636 c y P = aeval (Sum.elim c y) P := by
  simp [aux_sym_636, aeval_def, algebraMap_int_eq]

theorem aeval_of_mvpoly_lem_37 {γ ι Ξ S : Type} [CommRing S] (pt : ι → Ξ) (a : γ → S) (b : Ξ → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval (Sum.elim a b) (rename (Sum.map id pt) P) =
        aux_sym_636 a (b ∘ pt) P := by
  have h : Sum.elim a b ∘ Sum.map id pt = Sum.elim a (b ∘ pt) := by
    funext k
    cases k <;> rfl
  rw [aeval_rename, aeval_eq_of_mvpoly_lem_60, h]

theorem transfer {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : AuxNs3435) {G : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S}
    (hI : mvpolyAevalDef_59 G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : aux_sym_388 G P) (h0 : aux_sym_636 c₀ (q ∘ pt) P = 0) :
    aux_sym_636 c (v ∘ pt) P = 0 := by
  rw [← aeval_of_mvpoly_lem_37]
  exact hI _ (aux_sym_10023 hB _ hP) (by rw [aeval_of_mvpoly_lem_37]; exact h0)

theorem eq_of_mvpoly_lem_79 {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : AuxNs3435) {G B : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S}
    (hI : mvpolyAevalDef_59 G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : aux_sym_388 B P) (h_step_27561 : B + 2 ≤ G) (p : Ξ)
    (hp : q p = aux_sym_636 c₀ (q ∘ pt) P) : aux_sym_636 c (v ∘ pt) P = v p := by
  have hb : aux_sym_388 (B + 1) (rename (Sum.map id pt) P) :=
    aux_sym_10023 hB _ (aux_sym_6714 hB (by omega) hP)
  have hX : aux_sym_388 (B + 1) (-X (Sum.inr p) : MvPolynomial (γ ⊕ Ξ) ℤ) :=
    aux_lem_16499 hB (aux_sym_6714 hB (by omega) (mvpoly_lem_226 hB _))
  have h := hI _ (aux_sym_6714 hB h_step_27561 (aux_lem_33424 hB hb hX)) (by
    rw [map_add, map_neg, aeval_of_mvpoly_lem_37, aeval_X, Sum.elim_inr, ← hp, add_neg_cancel])
  rw [map_add, map_neg, aeval_of_mvpoly_lem_37, aeval_X, Sum.elim_inr, add_neg_eq_zero] at h
  exact h

theorem aeval_eq_of_mvpoly_lem_14 {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ) :
    subst c P = map (aeval c).toRingHom (sumAlgEquiv ℤ τ γ (rename Sum.swap P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

theorem coeff_aeval_eq_of_mvpoly_lem {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ)
    (m : τ →₀ ℕ) :
    (subst c P).coeff m = aeval c ((sumAlgEquiv ℤ τ γ (rename Sum.swap P)).coeff m) := by
  rw [aeval_eq_of_mvpoly_lem_14, coeff_map]
  rfl

theorem eval_lem_30 {γ τ S : Type} [CommRing S] (c : γ → S) (y : τ → S)
    (P : MvPolynomial (γ ⊕ τ) ℤ) :
    eval y (subst c P) = aux_sym_636 c y P := by
  rw [aeval_eq_of_mvpoly_lem_60]
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp

theorem mvpoly_lem_10 {γ τ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq τ] (c : γ → S) (j : τ)
    (P : MvPolynomial (γ ⊕ τ) ℤ) : pderiv j (subst c P) = subst c (pderiv (Sum.inr j) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst, map_mul, pderiv_mul, map_add] at *
    rw [hp]
    rcases k with a | b
    · simp [pderiv_X]
    · by_cases hb : b = j
      · subst hb; simp [pderiv_X]
      · simp [pderiv_X, hb]

theorem matrix_det_of_mvpoly_lem_2 {γ σ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq σ] {r : ℕ}
    (c : γ → S)
    (ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ) (y : σ ⊕ Fin r → S) :
    eval y (aux_sym_343 fun i => subst c (ρ i)) =
      aux_sym_636 c y (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
  have h : (aux_sym_343 fun i => subst c (ρ i)) =
      subst c (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
    rw [aux_sym_343, show subst c (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det =
      (aeval (Sum.elim (fun k => C (c k)) X) :
          MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ →ₐ[ℤ] MvPolynomial (σ ⊕ Fin r) S).toRingHom
        (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det from rfl, RingHom.map_det]
    congr 1
    funext i j
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    exact mvpoly_lem_10 c (Sum.inr j) (ρ i)
  rw [h, eval_lem_30]

theorem mvpoly_matrix_eq_of_finset_lem_2 {γ σ S : Type} [CommRing S] [Fintype σ] [DecidableEq σ] [DecidableEq γ]
    (E : Finset σ)
    (R : σ → MvPolynomial (γ ⊕ σ) ℤ) (c : γ → S) (y : σ → S) :
    aux_sym_636 c y (Matrix.of fun i j => if i ∈ E then (if i = j then 1 else 0) else pderiv (Sum.inr j)
        (R i)).det =
      (Matrix.of fun i j => if i ∈ E then (if i = j then 1 else 0) else aux_sym_636 c y
          (pderiv (Sum.inr j) (R i))).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  split_ifs <;> simp

theorem aux_lem_12075 {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' δ g W D l' : ℕ}
    {𝓛 : AuxNs455 σ r} {c₀ : 𝓛.γ → F}
    {𝒩 : AuxNs5963 σ s 𝓛.s r r' Φ ψ} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F} {ν : Matrix (Fin r') (σ ⊕ Fin r) F} {q : Φ → F}
    {nm : Ξ → Φ}
    (h : MvpolyMatrixDetStruct 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm) (l : σ ⊕ Fin r) : ∃ p, 𝒩.name.x l =
        some (nm p) := by
  have hl : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg AuxNs4590.x h.names) l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hl
    exact absurd hl.symm (h.point.ne_zero l)
  | some φ =>
    obtain ⟨p, rfl⟩ := h.named (.inl l) φ hn
    exact ⟨p, rfl⟩

end AuxNs4281

open AuxNs4281 in
theorem aux_lem_17821 : AuxNs4281 := by
  intro hB σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 F _ c₀
    𝒩 x V A ν q nm c T v h hI aux_sym_6589 hT z
  classical
  choose pt aux_sym_2202 using aux_lem_12075 h
  have hx : x = (q ∘ nm) ∘ pt := funext fun l => by
    have hl : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg AuxNs4590.x h.names) l
    rw [aux_sym_2202 l] at hl
    exact hl.symm
  have hz : z.x = (v ∘ nm) ∘ pt := funext fun l => by
    show (𝒩.name.x l).elim 0 v = _
    rw [aux_sym_2202 l]
    rfl
  have hG : g ≤ auxDef_4920 (card σ + r) g W D l' := aux_le_lem_3338
  refine ⟨fun l => ?_, hT, fun i => ⟨?_, ?_⟩, ?_, fun i hi => ?_, ?_⟩
  · rw [hz]
    exact aux_sym_6589 _
  · rw [hz]
    exact transfer hB hI pt _ (aux_sym_6714 hB hG (h.size.2.2 i))
        (by rw [← hx]; exact h.point.zero i)
  · apply Finset.sup_le
    intro m hm
    by_contra hlt
    have e₀ := coeff_aeval_eq_of_mvpoly_lem c₀ (𝓛.ρ i) m
    have e₁ := coeff_aeval_eq_of_mvpoly_lem c (𝓛.ρ i) m
    have h0 : aeval c₀ ((sumAlgEquiv ℤ (σ ⊕ Fin r) 𝓛.γ (rename Sum.swap (𝓛.ρ i))).coeff m) = 0 := by
      rw [← e₀]
      by_contra aux_sym_8036
      exact hlt (le_trans (le_totalDegree (mem_support_iff.2 aux_sym_8036)) (h.degree i))
    have hQ := coeff_of_mvpoly_lem_10 hB _ (aux_sym_10023 hB Sum.swap (h.size.2.2 i)) m
    have h1 := hI (rename Sum.inl _) (aux_sym_6714 hB hG (aux_sym_10023 hB Sum.inl hQ))
      (by rw [aeval_rename, Sum.elim_comp_inl]; exact h0)
    rw [aeval_rename, Sum.elim_comp_inl, ← e₁] at h1
    exact mem_support_iff.1 hm h1
  · obtain ⟨p, hp⟩ := h.jacobian
    have aux_sym_5952 := det_of_mvpoly_matrix_lem_9 hB (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (𝓛.ρ i))
      (fun i _ => mvpoly_lem_307 hB (h.size.2.2 i) _)
    rw [Fintype.card_fin] at aux_sym_5952
    rw [matrix_det_of_mvpoly_lem_2, hz, eq_of_mvpoly_lem_79 hB hI pt _ aux_sym_5952 (aux_le_lem_6606 (by omega)) p
      (by rw [← hx, ← matrix_det_of_mvpoly_lem_2, ← coe_aeval_eq_eval]; exact hp)]
    exact aux_sym_6589 _
  · have h0 : eval (x ∘ Sum.inl) (subst c₀ (𝓛.R i)) = 0 := by
      have h0 := h.point.etale.1 i hi
      rw [aeval_def, Algebra.algebraMap_self] at h0
      exact h0
    rw [eval_lem_30, hx] at h0
    rw [hz]
    exact transfer hB hI (pt ∘ Sum.inl) _ (aux_sym_6714 hB hG (h.size.2.1 i)) h0
  · obtain ⟨p, hp⟩ := h.etale
    have hE := det_of_mvpoly_matrix_lem_9 hB (g := 2 * g) (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then
        (if i = j then (1 : MvPolynomial (𝓛.γ ⊕ σ) ℤ) else 0) else pderiv (Sum.inr j) (𝓛.R i))
      (fun i j => by
        simp only [Matrix.of_apply]
        split_ifs
        · exact aux_sym_413 hB _
        · exact mvpoly_lem_83 hB _
        · exact mvpoly_lem_307 hB (h.size.2.1 i) _)
    rw [hx] at hp
    have e := eq_of_mvpoly_lem_79 hB hI (pt ∘ Sum.inl) _ hE (aux_le_lem_6606 (by omega)) p
      (by rw [mvpoly_matrix_eq_of_finset_lem_2]; exact hp)
    rw [hz, ← mvpoly_matrix_eq_of_finset_lem_2]
    exact (congrArg IsUnit e).mpr (aux_sym_6589 (nm p))

end aux_sym_5167.AuxNs108.AuxNs400

end

noncomputable section
namespace aux_sym_5167.AuxNs108.AuxNs400
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.One
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open Fintype (card)
open aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207
variable {F : Type} [Field F]

namespace AuxNs3376

theorem aeval_eq_of_mvpoly_lem_60 {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aux_sym_636 c x P = aeval (Sum.elim c x) P := by
  rw [aux_sym_636, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem aux_sym_2151 {γ ι : Type} (c : γ → F) (x : ι → F) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

theorem mvpoly_lem_10 {γ ι : Type} (c : γ → F) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

theorem mvpoly_aeval_eq_lem_48 {γ ι : Type} (c : γ → F) (x : ι → F) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (subst c q)) = aeval (Sum.elim c x) (pderiv (Sum.inr l) q) := by
  rw [mvpoly_lem_10, aux_sym_2151]

theorem aux_sym_3880 (hB : AuxNs3435) {g g' : ℕ} (h : g ≤ g') {τ : Type} {w : τ → F} {y : F}
    (hy : AuxNs6360 g w y) : AuxNs6360 g' w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨a, b, (hB τ τ g g' a a).1 h ha, (hB τ τ g g' b b).1 h hb, h0, hab⟩

theorem mvpoly_lem_83 (hB : AuxNs3435) {τ : Type} (g : ℕ) : aux_sym_388 g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

theorem mvpoly_lem_307 (hB : AuxNs3435) {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : aux_sym_388 g P) (i : τ) :
    aux_sym_388 (2 * g) (pderiv i P) :=
  (hB τ τ g g P P).2.2.2.2.2.2.2.2.1 h i

theorem aux_sym_10023 (hB : AuxNs3435) {τ τ' : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : aux_sym_388 g P)
    (f : τ → τ') : aux_sym_388 g (rename f P) :=
  (hB τ τ' g g P P).2.2.2.2.2.2.2.2.2.1 h f

theorem mvpoly_lem_256 (hB : AuxNs3435) {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    aux_sym_388 g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  · exact mvpoly_lem_83 hB g

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : AuxNs455 σ r) {c₀ : 𝓛.γ → F}

def mvpolyMatrixDef_8 : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim (fun j => if l = .inl j then 1 else 0)
      (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def mvpolyDef_209 (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0

def mvpolyMatrixFinsetDef : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim
    (fun j => if j ∈ Finset.univ.map 𝓛.e then (if l = .inl j then 1 else 0) else
      Sum.elim (fun l' => rename (Sum.map id Sum.inl) (pderiv (.inr l') (𝓛.R j))) 0 l)
    (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def mvpolyDef_333 (k : Fin 𝓛.s) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if j = 𝓛.e k then 1 else 0) 0

theorem eq_zero_of_mvpoly_sum_lem {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
    (h_step_31185 : aux_sym_6738 𝓛 c₀ x V A) (u : σ ⊕ Fin r → F) (hσ : ∀ j, u (.inl j) = 0)
    (htan : ∀ i, ∑ l, aeval (Sum.elim c₀ x) (pderiv (.inr l) (𝓛.ρ i)) * u l = 0) : u = 0 := by
  set J : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun i m => aeval (Sum.elim c₀ x) (pderiv (.inr (.inr m)) (𝓛.ρ i)) with aux_sym_5952
  have aux_sym_6395 : J.det ≠ 0 := by
    have h := h_step_31185.aeval_fld_4
    rw [aux_sym_343, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
    convert h using 2
    ext i m
    simp only [aux_sym_5952, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.coe_toRingHom]
    rw [mvpoly_aeval_eq_lem_48]
  have aux_sym_6589 : J.mulVec (u ∘ Sum.inr) = 0 := by
    funext i
    have h := htan i
    rw [Fintype.sum_sum_type] at h
    simpa [hσ, aux_sym_5952, Matrix.mulVec, dotProduct] using h
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero aux_sym_6395 aux_sym_6589
  funext l
  rcases l with j | m
  · exact hσ j
  · exact congrFun h0 m

variable {𝓛} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}

omit [Fintype σ] in
theorem aux_lem_9706 (hB : AuxNs3435) {g : ℕ} (hS : 𝓛.AuxNs32 g) (a l : σ ⊕ Fin r) :
    aux_sym_388 (2 * g) (mvpolyMatrixDef_8 𝓛 a l) := by
  rcases a with j | i
  · simp only [mvpolyMatrixDef_8, Matrix.of_apply, Sum.elim_inl]
    exact mvpoly_lem_256 hB _ _
  · exact mvpoly_lem_307 hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem aux_lem_20573 (hB : AuxNs3435) (g : ℕ) (i : σ) (a : σ ⊕ Fin r) :
    aux_sym_388 (2 * g) (mvpolyDef_209 𝓛 i a) := by
  rcases a with j | i'
  · exact mvpoly_lem_256 hB _ _
  · exact mvpoly_lem_83 hB _

omit [Fintype σ] in
theorem aux_lem_2672 (hB : AuxNs3435) {g : ℕ} (hS : 𝓛.AuxNs32 g) (a l : σ ⊕ Fin r) :
    aux_sym_388 (2 * g) (mvpolyMatrixFinsetDef 𝓛 a l) := by
  rcases a with j | i
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · simp only [mvpolyMatrixFinsetDef, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      exact mvpoly_lem_256 hB _ _
    · simp only [mvpolyMatrixFinsetDef, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      rcases l with l' | m
      · exact aux_sym_10023 hB (mvpoly_lem_307 hB (hS.2.1 j) (.inr l')) _
      · exact mvpoly_lem_83 hB _
  · exact mvpoly_lem_307 hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem aux_lem_31027 (hB : AuxNs3435) (g : ℕ) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    aux_sym_388 (2 * g) (mvpolyDef_333 𝓛 k a) := by
  rcases a with j | i'
  · exact mvpoly_lem_256 hB _ _
  · exact mvpoly_lem_83 hB _

theorem aeval_sum_lem_12 (h_step_31185 : aux_sym_6738 𝓛 c₀ x V A) (i : σ) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim c₀ x) (mvpolyMatrixDef_8 𝓛 a l) * V i l = aeval (Sum.elim c₀ x) (mvpolyDef_209 𝓛 i a) := by
  rcases a with j | i'
  · simp [mvpolyMatrixDef_8, mvpolyDef_209, apply_ite, h_step_31185.dual i j]
  · simpa [mvpolyMatrixDef_8, mvpolyDef_209, aeval_eq_of_mvpoly_lem_60] using h_step_31185.tangent i i'

theorem eq_zero_of_aeval_sum_lem_2 (h_step_31185 : aux_sym_6738 𝓛 c₀ x V A) (u : σ ⊕ Fin r → F)
    (hu : ∀ a, ∑ l, aeval (Sum.elim c₀ x) (mvpolyMatrixDef_8 𝓛 a l) * u l = 0) : u = 0 := by
  refine eq_zero_of_mvpoly_sum_lem 𝓛 h_step_31185 u (fun j => ?_) (fun i => ?_)
  · simpa [mvpolyMatrixDef_8, apply_ite] using hu (.inl j)
  · simpa only [mvpolyMatrixDef_8, Matrix.of_apply, Sum.elim_inr] using hu (.inr i)

theorem aeval_sum_lem_5 (h_step_31185 : aux_sym_6738 𝓛 c₀ x V A) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim c₀ x) (mvpolyMatrixFinsetDef 𝓛 a l) * A k l = aeval (Sum.elim c₀ x) (mvpolyDef_333 𝓛 k a) := by
  rcases a with j | i'
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
      simp [mvpolyMatrixFinsetDef, mvpolyDef_333, apply_ite, h_step_31185.aux_sym_1516 k i, 𝓛.e.injective.eq_iff, eq_comm]
    · have aux_sym_8036 : j ≠ 𝓛.e k := fun h => hj (h ▸ Finset.mem_map_of_mem _ (Finset.mem_univ k))
      have h := (h_step_31185.aux_sym_8078 k).2 j hj
      simp only [aeval_eq_of_mvpoly_lem_60] at h
      simp only [mvpolyMatrixFinsetDef, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      simp [mvpolyDef_333, aux_sym_8036, Fintype.sum_sum_type, aeval_rename, Sum.elim_comp_map, h]
  · simpa [mvpolyMatrixFinsetDef, mvpolyDef_333, aeval_eq_of_mvpoly_lem_60] using (h_step_31185.aux_sym_8078 k).1 i'

theorem eq_zero_of_aeval_sum_lem_3 (h_step_31185 : aux_sym_6738 𝓛 c₀ x V A) (u : σ ⊕ Fin r → F)
    (hu : ∀ a, ∑ l, aeval (Sum.elim c₀ x) (mvpolyMatrixFinsetDef 𝓛 a l) * u l = 0) : u = 0 := by
  have hσ : u ∘ Sum.inl = 0 := by
    refine h_step_31185.etale.2 _ (fun l hl => ?_) (fun i hi => ?_)
    · have h := hu (.inl l)
      simp only [mvpolyMatrixFinsetDef, Matrix.of_apply, Sum.elim_inl, hl, ↓reduceIte] at h
      simpa [apply_ite] using h
    · have h := hu (.inl i)
      simp only [mvpolyMatrixFinsetDef, Matrix.of_apply, Sum.elim_inl, hi, ↓reduceIte, Fintype.sum_sum_type,
          Sum.elim_inr,
        Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero, aeval_rename,
            Sum.elim_comp_map] at h
      simp only [mvpoly_aeval_eq_lem_48, Function.comp_apply]
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm]
      rfl
  exact eq_zero_of_mvpoly_sum_lem 𝓛 h_step_31185 u (fun j => congrFun hσ j)
    (fun i => by simpa only [mvpolyMatrixFinsetDef, Matrix.of_apply, Sum.elim_inr] using hu (.inr i))

end AuxNs3376

open AuxNs3376 in
theorem aux_lem_26352 : AuxNs3376 := by
  intro hB hC σ _ _ r g 𝓛 F _ c₀
    x V A hS h_step_31185 l
  have hsize : (card (σ ⊕ Fin r) + 1) * (2 * g + card (σ ⊕ Fin r) + 1) ≤
      auxDef_621 (card σ + r) g := by
    rw [Fintype.card_sum, Fintype.card_fin, auxDef_621]
    exact Nat.mul_le_mul le_rfl (by omega)
  refine ⟨fun i => ?_, fun k => ?_⟩
  · exact aux_sym_3880 hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ F (Sum.elim c₀ x) (mvpolyMatrixDef_8 𝓛)
        (mvpolyDef_209 𝓛 i)
      (V i) (aux_lem_9706 hB hS) (aux_lem_20573 hB g i) (eq_zero_of_aeval_sum_lem_2 h_step_31185)
          (aeval_sum_lem_12 h_step_31185 i) l)
  · exact aux_sym_3880 hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ F (Sum.elim c₀ x) (mvpolyMatrixFinsetDef 𝓛)
        (mvpolyDef_333 𝓛 k)
      (A k) (aux_lem_2672 hB hS) (aux_lem_31027 hB g k) (eq_zero_of_aeval_sum_lem_3 h_step_31185)
          (aeval_sum_lem_5 h_step_31185 k) l)

end aux_sym_5167.AuxNs108.AuxNs400

end
