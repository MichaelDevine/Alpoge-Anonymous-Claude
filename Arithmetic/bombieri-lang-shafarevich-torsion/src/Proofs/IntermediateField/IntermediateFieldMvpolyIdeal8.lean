import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleDefs
set_option autoImplicit false

namespace AuxNs5267.AuxNs5404
open MvPolynomial IntermediateField Filter aux_sym_10583 AuxNs aux_sym_10583.aux_sym_5787
noncomputable section

section
variable {K V V' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V'] {g : V → V} {δ : ℕ} {y : V}
def AuxStruct26 (K : Type) [Field K] [Module K V] (g : V → V) (y : V) : Prop := ∃ (m n : ℕ) (c : K), m < n ∧ g^[n] y = c • g^[m] y
variable (hg : ∀ (c : K) y, g (c • y) = c ^ δ • g y)
include hg
theorem aux_eq_lem_8483 (n : ℕ) (c : K) (y : V) : g^[n] (c • y) = c ^ δ ^ n • g^[n] y := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hg, ← pow_mul, pow_succ]
theorem AuxStruct26.smul (h : AuxStruct26 K g y) {c : K} (hc : c ≠ 0) : AuxStruct26 K g (c • y) := by
  obtain ⟨m, n, e, h1, h2⟩ := h
  exact ⟨m, n, c ^ δ ^ n * e * (c ^ δ ^ m)⁻¹, h1, by
    rw [aux_eq_lem_8483 hg, aux_eq_lem_8483 hg, h2, smul_smul, smul_smul, inv_mul_cancel_right₀ (pow_ne_zero _ hc)]⟩
theorem AuxStruct26.aux_sym_387 (h : AuxStruct26 K g y) : AuxStruct26 K g (g y) := by
  obtain ⟨m, n, e, h1, h2⟩ := h
  exact ⟨m, n, e ^ δ, h1, by
    rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, Function.iterate_succ_apply', Function.iterate_succ_apply',
      h2, hg]⟩
theorem AuxStruct26.lift (h : AuxStruct26 K g y) (hδ : δ ≠ 0) {g' : V' → V'} {r : ℕ} {Z : V → V' → Prop} (step : ∀ v z, Z v z → Z (g v) (g' z))
    (scale : ∀ v z (c : K), c ≠ 0 → Z v z → Z (c • v) (c ^ r • z)) (fin : ∀ v, {z | Z v z}.Finite) {w : V'} (hw : Z y w) :
    AuxStruct26 K g' w := by
  obtain ⟨m, p, c, hc, he⟩ : ∃ (m p : ℕ) (c : K), c ≠ 0 ∧ g^[p + 1] (g^[m] y) = c • g^[m] y := by
    obtain ⟨m, n, c, h1, h2⟩ := h
    rcases eq_or_ne c 0 with rfl | hc
    · exact ⟨n, 0, 1, one_ne_zero, by rw [h2, aux_eq_lem_8483 hg]; simp [hδ]⟩
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h1
      exact ⟨m, p, c, hc, by rw [← h2, ← Function.iterate_add_apply, add_comm, add_assoc]⟩
  have key : ∀ s, ∃ e : K, e ≠ 0 ∧ g^[(p + 1) * s + m] y = e • g^[m] y := fun s => by
    induction s with
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | succ s ih =>
      obtain ⟨e, h1, h2⟩ := ih
      exact ⟨e ^ δ ^ (p + 1) * c, mul_ne_zero (pow_ne_zero _ h1) hc, by
        rw [show (p + 1) * (s + 1) + m = (p + 1) + ((p + 1) * s + m) by ring, Function.iterate_add_apply, h2, aux_eq_lem_8483 hg, he,
          smul_smul]⟩
  choose e e0 e1 using key
  have it : ∀ t, Z (g^[t] y) (g'^[t] w) := fun t => by
    induction t with
    | zero => exact hw
    | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact step _ _ ih
  obtain ⟨a, b, h1, h2⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun s : ℕ => (e s)⁻¹ ^ r • g'^[(p + 1) * s + m] w)
    (fun s => by
      have := scale _ _ _ (inv_ne_zero (e0 s)) (it ((p + 1) * s + m))
      rwa [e1, inv_smul_smul₀ (e0 s)] at this) (fin (g^[m] y))
  refine ⟨_, _, e b ^ r * (e a)⁻¹ ^ r, Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h1 p.succ_pos) m, ?_⟩
  rw [← smul_smul, show _ • _ = _ • _ from h2, inv_pow, smul_inv_smul₀ (pow_ne_zero _ (e0 b))]
end

theorem aux_eq_lem_140 {M δ : ℕ} {k : Type} [Field k] {F : Fin (M + 1) → AuxStruct153 M k} (hF : ∀ j, (F j).IsHomogeneous δ) (c : k)
    (y : Fin (M + 1) → k) : aux_sym_387 F (c • y) = c ^ δ • aux_sym_387 F y := funext fun j => aeval_eq_of_mvpoly_lem_2 (hF j) c y

variable {σ : AuxStruct286} {ι ι' : Type}

theorem aux_sym_4951 {T : Type} {φ : σ.I → T → Prop} (h : ∀ u : σ.I → T, ∀ᶠ i in σ.U, φ i (u i)) : ∀ᶠ i in σ.U, ∀ a, φ i a :=
  by_contra fun hn => by
  obtain ⟨u, hu⟩ := ((Ultrafilter.eventually_not.2 hn).mono fun i h => not_forall.1 h).choice
  obtain ⟨i, a, b⟩ := (hu.and (h u)).exists
  exact a b
def aux_sym_212 (y : ι → σ.Q) (i : σ.I) : ι → aux_sym_7787 := fun j => σ.rep (y j) i
def aux_sym_7426 (u : σ.I → ι → aux_sym_7787) : ι → σ.Q := fun j => ((fun i => u i j : σ.I → aux_sym_7787) : σ.Q)
theorem eventually_eq_lem_35 [Finite ι] (u : σ.I → ι → aux_sym_7787) : ∀ᶠ i in σ.U, aux_sym_212 (aux_sym_7426 u) i = u i :=
  (eventually_all.2 fun j => σ.aux_eq_lem_16547 fun i => u i j).mono fun _ h => funext h
theorem aux_lem_26212 [Finite ι] (c : σ.Q) (y : ι → σ.Q) : ∀ᶠ i in σ.U, aux_sym_212 (c • y) i = σ.rep c i • aux_sym_212 y i :=
  (eventually_all.2 fun j => σ.aux_lem_18978 c (y j)).mono fun _ h => funext h
def aux_sym_4565 (P : MvPolynomial ι σ.Q) : MvPolynomial ι (σ.I → aux_sym_7787) := ∑ α ∈ P.support, monomial α (σ.rep (P.coeff α))
def aux_sym_297 (P : MvPolynomial ι σ.Q) (i : σ.I) : MvPolynomial ι aux_sym_7787 := MvPolynomial.map (Pi.evalRingHom (fun _ => aux_sym_7787) i) (aux_sym_4565 P)
open Classical in
theorem coeff_eq_zero_of_mvpoly_lem_15 (P : MvPolynomial ι σ.Q) (i : σ.I) (α : ι →₀ ℕ) :
    (aux_sym_297 P i).coeff α = if P.coeff α = 0 then 0 else σ.rep (P.coeff α) i := by
  rw [aux_sym_297, coeff_map, aux_sym_4565]
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, ne_eq, ite_not]
  split_ifs <;> rfl
theorem aux_lem_15200 (P : MvPolynomial ι σ.Q) (α : ι →₀ ℕ) : ∀ᶠ i in σ.U, σ.rep (P.coeff α) i = (aux_sym_297 P i).coeff α :=
  (σ.eventually_iff_lem_3 (P.coeff α)).mono fun i h => by
    rw [coeff_eq_zero_of_mvpoly_lem_15]
    split_ifs with e
    exacts [h.2 e, rfl]
theorem of_mvpoly_lem_238 {P : MvPolynomial ι σ.Q} {δ : ℕ} (h : P.IsHomogeneous δ) (i : σ.I) : (aux_sym_297 P i).IsHomogeneous δ := fun α hα =>
  h fun e => hα (by rw [coeff_eq_zero_of_mvpoly_lem_15, if_pos e])
theorem eventually_aeval_eq_of_mvpoly_lem (P : MvPolynomial ι σ.Q) (y : ι → σ.Q) : ∀ᶠ i in σ.U, σ.rep (aeval y P) i = aeval (aux_sym_212 y i) (aux_sym_297 P i) := by
  have e : MvPolynomial.map (Germ.coeRingHom (σ.U : Filter σ.I)) (aux_sym_4565 P) = P := by
    rw [aux_sym_4565, map_sum]
    exact (Finset.sum_congr rfl fun α _ => (map_monomial _ _ _).trans (congrArg _ (σ.aux_eq_lem_15725 _))).trans P.as_sum.symm
  have e' := map_eval (Germ.coeRingHom (σ.U : Filter σ.I)) (fun j => σ.rep (y j)) (aux_sym_4565 P)
  rw [e, show (Germ.coeRingHom (σ.U : Filter σ.I) ∘ fun j => σ.rep (y j)) = y from funext fun j => σ.aux_eq_lem_15725 _] at e'
  exact (σ.eventually_eq_lem_4 e'.symm).mono fun i h => h.trans (map_eval (Pi.evalRingHom (fun _ => aux_sym_7787) i) _ _)
theorem aux_lem_529 [Finite ι] [Finite ι'] (Γ : Ideal (MvPolynomial (ι ⊕ ι') σ.Q)) : ∃ Z : σ.I → (ι → aux_sym_7787) → (ι' → aux_sym_7787) → Prop,
    ∀ v z, Γ ≤ aux_sym_407 σ.Q (Sum.elim v z) ↔ ∀ᶠ i in σ.U, Z i (aux_sym_212 v i) (aux_sym_212 z i) := by
  obtain ⟨s, rfl⟩ : Γ.FG := IsNoetherian.noetherian Γ
  refine ⟨fun i v z => ∀ g ∈ s, aeval (Sum.elim v z) (aux_sym_297 g i) = 0, fun v z => ?_⟩
  rw [Ideal.span_le, eventually_all_finset]
  refine forall₂_congr fun g _ => (σ.eventually_iff_lem_21 (a := aeval (Sum.elim v z) g) (b := 0)).trans (eventually_congr ?_)
  filter_upwards [eventually_aeval_eq_of_mvpoly_lem g (Sum.elim v z), σ.aux_lem_22072] with i a b
  rw [a, b, show aux_sym_212 (Sum.elim v z) i = Sum.elim (aux_sym_212 v i) (aux_sym_212 z i) from funext fun j => by cases j <;> rfl]

theorem aux_sym_2222 (D : AuxStruct28 σ) (j : Fin (D.M + 1)) : (D.F j).IsHomogeneous D.δ := fun α hα => by_contra fun e => hα (σ.eventually_iff_lem_21.2 (by
  filter_upwards [D.lim j α, σ.aux_lem_22072] with i a b
  rw [a, b]; exact by_contra fun h => e (D.fld_2081 i j h)))
theorem eventually_eq_lem_28 (D : AuxStruct28 σ) (y : Fin (D.M + 1) → σ.Q) : ∀ᶠ i in σ.U, aux_sym_212 (aux_sym_387 D.F y) i = aux_sym_387 (D.f i) (aux_sym_212 y i) := by
  filter_upwards [eventually_all.2 fun j => eventually_aeval_eq_of_mvpoly_lem (D.F j) y, eventually_all.2 fun j => (eventually_all_finite
    (Finsupp.finite_of_nat_weight_le (1 : Fin (D.M + 1) → ℕ) (fun _ => one_ne_zero) D.δ)).2 fun α _ =>
      (D.lim j α).and (aux_lem_15200 (D.F j) α)] with i a b
  refine funext fun j => (a j).trans (congrArg _ (MvPolynomial.ext _ _ fun α => by_contra fun e => ?_))
  refine e ((b j α (le_of_eq (by_contra fun h => e ?_))).elim fun c d => d.symm.trans c)
  have c : (D.f i j).coeff α = 0 := by_contra fun c => h (D.fld_2081 i j c)
  rw [c]; exact by_contra fun c => h (of_mvpoly_lem_238 (aux_sym_2222 D j) i c)

def aux_sym_8248 (t : σ.I → aux_sym_7787 ≃ₐ[ℚ] aux_sym_7787) : σ.Q →+* σ.Q where
  toFun a := ((fun i => t i (σ.rep a i) : σ.I → aux_sym_7787) : σ.Q)
  map_one' := Germ.coe_eq.2 (σ.aux_lem_21447.mono fun i h => (congrArg (t i) h).trans (map_one _))
  map_zero' := Germ.coe_eq.2 (σ.aux_lem_22072.mono fun i h => (congrArg (t i) h).trans (map_zero _))
  map_mul' a b := Germ.coe_eq.2 ((σ.aux_lem_18978 a b).mono fun i h => (congrArg (t i) h).trans (map_mul _ _ _))
  map_add' a b := Germ.coe_eq.2 ((σ.aux_lem_10383 a b).mono fun i h => (congrArg (t i) h).trans (map_add _ _ _))
theorem aux_iff_lem_145 {a : σ.Q} : aux_sym_9152 a ↔ ∀ τ ∈ Set.range (aux_sym_8248 (σ := σ)), τ a = a := by
  refine ⟨?_, fun h => ?_⟩
  · rintro h _ ⟨t, rfl⟩
    exact Eq.trans (Germ.coe_eq.2 (h.mono fun i ⟨q, e⟩ => by show t i _ = _; rw [e, map_ratCast])) (σ.aux_eq_lem_15725 a)
  · refine (aux_sym_4951 (φ := fun i (t : aux_sym_7787 ≃ₐ[ℚ] aux_sym_7787) => t (σ.rep a i) = σ.rep a i) fun t =>
      Germ.coe_eq.1 ((h _ ⟨t, rfl⟩).trans (σ.aux_eq_lem_15725 a).symm)).mono fun i h => ?_
    obtain ⟨q, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 h
    exact ⟨q, e.symm.trans (eq_ratCast _ q)⟩

theorem aux_lem_590 (D : AuxStruct28 σ) {y : Fin (D.M + 1) → σ.Q} (h0 : y ≠ 0) (h1 : D.I ≤ aux_sym_407 σ.Q y)
    (h2 : ∀ᶠ i in σ.U, AuxStruct26 aux_sym_7787 (aux_sym_387 (D.f i)) (aux_sym_212 y i)) {c : σ.Q} (hc : c ≠ 0) (h3 : ∀ j, aux_sym_9152 (c * y j)) : c • y ∈ D.P := by
  refine ⟨smul_ne_zero hc h0, of_mvpoly_lem_378 D.hom (fun _ _ h _ => h1 h) c, h3, ?_⟩
  filter_upwards [h2, aux_lem_26212 c y, σ.eventually_iff_lem_3 c] with i a b d
  show AuxStruct26 aux_sym_7787 (aux_sym_387 (D.f i)) (aux_sym_212 (c • y) i)
  rw [b]; exact a.smul (aux_eq_lem_140 (D.fld_2081 i)) fun e => hc (d.1 e)

theorem aux_sym_2804 : AuxNs6120 := fun σ D => by
  obtain ⟨L, _, _, x, hx, -⟩ := aux_lem_9777 D.I D.prime
  have e := aux_eq_lem_10676.trans hx
  have hδ : D.δ ≠ 0 := (zero_lt_two.trans_le D.two).ne'
  have hd : ∀ G ∉ D.I, ∃ p ∈ D.P, aeval p G ≠ 0 := fun G hG => by_contra fun hn => hG (by
    rw [← sum_homogeneousComponent G]
    refine sum_mem fun m _ => by_contra fun a => ?_
    obtain ⟨p, hp, b⟩ := D.dense _ m (homogeneousComponent_isHomogeneous m G) a
    have := aux_eq_lem_8900 (x := p) (G := G) (H := 0) (β := 0) (Set.infinite_range_of_injective
      (f := fun n : ℕ => ((n + 1 : ℕ) : σ.Q)) (Nat.cast_injective.comp Nat.succ_injective)) (by
        rintro _ ⟨n, rfl⟩
        rw [zero_mul]
        exact by_contra fun c => hn ⟨_, aux_lem_590 D.toAuxStruct28 hp.1 hp.2.1 hp.2.2.2 (Nat.cast_ne_zero.2 n.succ_ne_zero) fun j =>
          aux_iff_lem_145.2 fun τ hτ => by rw [map_mul, map_natCast, aux_iff_lem_145.1 (hp.2.2.1 j) τ hτ], c⟩)
    exact b ((coeff_aeval_eq_of_mvpoly_lem_6 G m).symm.trans (by rw [this]; simp)))
  obtain ⟨l, hl⟩ : ∃ l, up σ.Q x l ≠ 0 := by
    obtain ⟨p, hp, -⟩ := hd 1 ((Ideal.ne_top_iff_one _).1 D.prime.ne_top)
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hp.1
    exact ⟨l, fun h => hl ((aeval_X p l).symm.trans (hp.2.1 (e.le ((aeval_X _ l).trans h))))⟩
  obtain ⟨C⟩ := aux_sym_5928 (Set.range (aux_sym_8248 (σ := σ))) (Y := D.P) hδ aux_lem_14863 (by rw [e]; exact D.hom) hl (aux_sym_2222 D.toAuxStruct28)
    (by rw [e]; exact D.maps) (by rw [e]; exact D.nd) (by rw [e]; exact D.dim) (by rw [e]; exact fun p hp => hp.2.1)
    (by rw [e]; exact hd) fun p hp τ hτ => ⟨fun i => aux_iff_lem_145.1 (hp.2.2.1 i) τ hτ, by
      obtain ⟨c, hc⟩ := D.aux_sym_472 p hp
      exact ⟨c, fun h => hc.1 (by rw [h, zero_smul]), fun i => aux_iff_lem_145.1 (hc.2.2.1 i) τ hτ⟩⟩
  let E : AuxStruct28 σ := ⟨C.N, D.δ, D.two, fun i j => aux_sym_297 (C.G j) i, fun i j => of_mvpoly_lem_238 (C.aux_sym_9818 j) i, C.G, fun j α => aux_lem_15200 _ α, C.I,
    C.prime, C.hom, C.maps, C.nd⟩
  obtain ⟨Z, aux_sym_5944⟩ := aux_lem_529 C.Γ
  have hZ' : ∀ v z, (∀ᶠ i in σ.U, Z i (v i) (z i)) → C.Γ ≤ aux_sym_407 σ.Q (Sum.elim (aux_sym_7426 v) (aux_sym_7426 z)) := fun v z h => (aux_sym_5944 _ _).2 (by
    filter_upwards [h, eventually_eq_lem_35 v, eventually_eq_lem_35 z] with i a b c
    rwa [b, c])
  have aux_sym_7014 := aux_sym_4951 (φ := fun i (u : _ × _) => Z i u.1 u.2 → Z i (aux_sym_387 (D.f i) u.1) (aux_sym_387 (E.f i) u.2)) fun u =>
    Ultrafilter.eventually_imp.2 fun h => by
      filter_upwards [(aux_sym_5944 _ _).1 (C.step _ _ (hZ' _ _ h)), eventually_eq_lem_28 D.toAuxStruct28 (aux_sym_7426 fun i => (u i).1), eventually_eq_lem_28 E (aux_sym_7426 fun i => (u i).2),
        eventually_eq_lem_35 fun i => (u i).1, eventually_eq_lem_35 fun i => (u i).2] with i a b c d d'
      rw [← d, ← d', ← b, ← c]; exact a
  have aux_sym_619 := aux_sym_4951 (φ := fun i (u : _ × _ × aux_sym_7787) => u.2.2 ≠ 0 ∧ Z i u.1 u.2.1 → Z i (u.2.2 • u.1) (u.2.2 ^ C.r • u.2.1)) fun u =>
    Ultrafilter.eventually_imp.2 fun h => by
      obtain ⟨c, hc⟩ : ∃ c : σ.Q, ∀ᶠ i in σ.U, σ.rep c i = (u i).2.2 := ⟨_, σ.aux_eq_lem_16547 fun i => (u i).2.2⟩
      obtain ⟨i, a, b, d⟩ := (h.and (hc.and (σ.eventually_iff_lem_3 c))).exists
      filter_upwards [(aux_sym_5944 _ _).1 (C.scale _ _ c (fun e => a.1 (b.symm.trans (d.2 e))) (hZ' _ _ (h.mono fun _ h => h.2))),
        aux_lem_26212 c (aux_sym_7426 fun i => (u i).1), aux_lem_26212 (c ^ C.r) (aux_sym_7426 fun i => (u i).2.1), eventually_eq_lem_35 fun i => (u i).1,
        eventually_eq_lem_35 fun i => (u i).2.1, hc, σ.aux_lem_8620 c C.r] with i a b c d d' f g
      rwa [b, c, d, d', g, f] at a
  have aux_sym_2634 := aux_sym_4951 (φ := fun i (u : _ × (ℕ → _)) => (∀ n, Z i u.1 (u.2 n)) → ¬ Function.Injective u.2) fun u =>
    Ultrafilter.eventually_imp.2 fun h => by
      obtain ⟨a, b, h1, h2⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => aux_sym_7426 fun i => (u i).2 n)
        (fun n => hZ' _ _ (h.mono fun _ h => h n)) (C.fin (aux_sym_7426 fun i => (u i).1))
      filter_upwards [eventually_eq_lem_35 fun i => (u i).2 a, eventually_eq_lem_35 fun i => (u i).2 b] with i c d f
      exact h1.ne (f (c.symm.trans ((congrArg (aux_sym_212 · i) h2).trans d)))
  refine ⟨⟨E, D.κ, D.pos, C.dim, fun y hy => ?_, fun G _ _ hG => ?_⟩, C.lin, C.aux_sym_7045⟩
  · have a0 : aux_sym_387 C.G y ≠ 0 := fun h => hy.1 (C.nd y hy.2.1 h)
    obtain ⟨l, hl⟩ := Function.ne_iff.1 a0
    replace hl : aeval y (C.G l) ≠ 0 := hl
    refine ⟨_, aux_lem_590 E a0 (fun P hP => (aeval_bind₁ y C.G P).symm.trans (hy.2.1 (C.maps P hP))) ?_ (inv_ne_zero hl) fun j =>
      aux_iff_lem_145.2 fun τ hτ => ?_⟩
    · filter_upwards [hy.2.2.2, eventually_eq_lem_28 E y] with i a b
      exact b ▸ AuxStruct26.aux_sym_387 (aux_eq_lem_140 (E.fld_2081 i)) a
    · have := aeval_iff_lem_7.1 (hy.2.1 (C.twist τ hτ j l))
      have s := aux_sym_1933 τ τ (fun _ => rfl) fun i => aux_iff_lem_145.1 (hy.2.2.1 i) τ hτ
      rw [map_sub, map_mul, map_mul, ← s, ← s, sub_eq_zero] at this
      rw [inv_mul_eq_div, map_div₀, div_eq_div_iff ((map_ne_zero τ).2 hl) hl]
      exact this.trans (mul_comm _ _)
  · obtain ⟨p, hp, z, a1, a2, a3, aux_sym_6438⟩ := C.dense (G * X 0) fun h => (C.prime.mem_or_mem h).elim hG fun h =>
      X_ne_zero _ (C.lin _ h (isHomogeneous_X _ _))
    rw [map_mul, aeval_X, mul_ne_zero_iff] at aux_sym_6438
    refine ⟨z, ⟨Function.ne_iff.2 ⟨0, aux_sym_6438.2⟩, a2, fun j => aux_iff_lem_145.2 fun τ hτ => a3 τ hτ j, ?_⟩, aux_sym_6438.1⟩
    filter_upwards [hp.2.2.2, (aux_sym_5944 _ _).1 a1, aux_sym_7014, aux_sym_619, aux_sym_2634] with i aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087 aux_sym_7089
    exact AuxStruct26.lift (aux_eq_lem_140 (D.fld_2081 i)) aux_sym_8407 hδ (fun v z => aux_sym_5404 (v, z)) (fun v z c hc h => aux_sym_9087 (v, z, c) ⟨hc, h⟩)
      (fun v => by_contra fun h => aux_sym_7089 (v, fun n => (Set.Infinite.natEmbedding _ h n).1)
        (fun n => (Set.Infinite.natEmbedding _ h n).2) (Subtype.val_injective.comp (Set.Infinite.natEmbedding _ h).injective)) aux_sym_6691

end
end AuxNs5267.AuxNs5404
