import Proofs.MatrixLinear.ArtinGaloisNs2462CoreArithmeticNs1474
set_option autoImplicit false

namespace MatrixLinearNs2160.ArtinGaloisNs2462
open MvPolynomial IntermediateField Filter ArtinGaloisNs3042 PolynomialRingsNs ArtinGaloisNs3042.ArtinGaloisNs1668
noncomputable section

section
variable {K V V' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V'] {g : V → V} {δ : ℕ} {y : V}
def CoreArithmeticNs170 (K : Type) [Field K] [Module K V] (g : V → V) (y : V) : Prop := ∃ (m n : ℕ) (c : K), m < n ∧ g^[n] y = c • g^[m] y
variable (hg : ∀ (c : K) y, g (c • y) = c ^ δ • g y)
include hg
theorem abs_ne_zero_lem_162 (n : ℕ) (c : K) (y : V) : g^[n] (c • y) = c ^ δ ^ n • g^[n] y := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hg, ← pow_mul, pow_succ]
theorem CoreArithmeticNs170.smul (h : CoreArithmeticNs170 K g y) {c : K} (hc : c ≠ 0) : CoreArithmeticNs170 K g (c • y) := by
  obtain ⟨m, n, e, h1, h2⟩ := h
  exact ⟨m, n, c ^ δ ^ n * e * (c ^ δ ^ m)⁻¹, h1, by
    rw [abs_ne_zero_lem_162 hg, abs_ne_zero_lem_162 hg, h2, smul_smul, smul_smul, inv_mul_cancel_right₀ (pow_ne_zero _ hc)]⟩
theorem CoreArithmeticNs170.matrix_linear_exists_lem_20 (h : CoreArithmeticNs170 K g y) : CoreArithmeticNs170 K g (g y) := by
  obtain ⟨m, n, e, h1, h2⟩ := h
  exact ⟨m, n, e ^ δ, h1, by
    rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, Function.iterate_succ_apply', Function.iterate_succ_apply',
      h2, hg]⟩
theorem CoreArithmeticNs170.lift (h : CoreArithmeticNs170 K g y) (hδ : δ ≠ 0) {g' : V' → V'} {r : ℕ} {Z : V → V' → Prop} (step : ∀ v z, Z v z → Z (g v) (g' z))
    (scale : ∀ v z (c : K), c ≠ 0 → Z v z → Z (c • v) (c ^ r • z)) (fin : ∀ v, {z | Z v z}.Finite) {w : V'} (hw : Z y w) :
    CoreArithmeticNs170 K g' w := by
  obtain ⟨m, p, c, hc, he⟩ : ∃ (m p : ℕ) (c : K), c ≠ 0 ∧ g^[p + 1] (g^[m] y) = c • g^[m] y := by
    obtain ⟨m, n, c, h1, h2⟩ := h
    rcases eq_or_ne c 0 with rfl | hc
    · exact ⟨n, 0, 1, one_ne_zero, by rw [h2, abs_ne_zero_lem_162 hg]; simp [hδ]⟩
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h1
      exact ⟨m, p, c, hc, by rw [← h2, ← Function.iterate_add_apply, add_comm, add_assoc]⟩
  have key : ∀ s, ∃ e : K, e ≠ 0 ∧ g^[(p + 1) * s + m] y = e • g^[m] y := fun s => by
    induction s with
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | succ s ih =>
      obtain ⟨e, h1, h2⟩ := ih
      exact ⟨e ^ δ ^ (p + 1) * c, mul_ne_zero (pow_ne_zero _ h1) hc, by
        rw [show (p + 1) * (s + 1) + m = (p + 1) + ((p + 1) * s + m) by ring, Function.iterate_add_apply, h2, abs_ne_zero_lem_162 hg, he,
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

theorem artin_galois_eq_lem_66 {M δ : ℕ} {k : Type} [Field k] {F : Fin (M + 1) → ArtinGaloisNs1316 M k} (hF : ∀ j, (F j).IsHomogeneous δ) (c : k)
    (y : Fin (M + 1) → k) : matrix_linear_exists_lem_20 F (c • y) = c ^ δ • matrix_linear_exists_lem_20 F y := funext fun j => artin_galois_eq_of_mvpoly_poly_lem (hF j) c y

variable {σ : CoreArithmeticNs3364} {ι ι' : Type}

theorem artin_galois_eventually_lem_82 {T : Type} {φ : σ.I → T → Prop} (h : ∀ u : σ.I → T, ∀ᶠ i in σ.U, φ i (u i)) : ∀ᶠ i in σ.U, ∀ a, φ i a :=
  by_contra fun hn => by
  obtain ⟨u, hu⟩ := ((Ultrafilter.eventually_not.2 hn).mono fun i h => not_forall.1 h).choice
  obtain ⟨i, a, b⟩ := (hu.and (h u)).exists
  exact a b
def matrix_linear_le_lem_32 (y : ι → σ.Q) (i : σ.I) : ι → ArtinGaloisStruct462 := fun j => σ.rep (y j) i
def artinGaloisDef_1108 (u : σ.I → ι → ArtinGaloisStruct462) : ι → σ.Q := fun j => ((fun i => u i j : σ.I → ArtinGaloisStruct462) : σ.Q)
theorem artin_galois_eventually_lem_110 [Finite ι] (u : σ.I → ι → ArtinGaloisStruct462) : ∀ᶠ i in σ.U, matrix_linear_le_lem_32 (artinGaloisDef_1108 u) i = u i :=
  (eventually_all.2 fun j => σ.artin_galois_iff_lem_880 fun i => u i j).mono fun _ h => funext h
theorem mvpoly_poly_eventually_lem_44 [Finite ι] (c : σ.Q) (y : ι → σ.Q) : ∀ᶠ i in σ.U, matrix_linear_le_lem_32 (c • y) i = σ.rep c i • matrix_linear_le_lem_32 y i :=
  (eventually_all.2 fun j => σ.combinatorics_graph_eventually_lem_20 c (y j)).mono fun _ h => funext h
def mvpoly_poly_le_of_submodule_lem (P : MvPolynomial ι σ.Q) : MvPolynomial ι (σ.I → ArtinGaloisStruct462) := ∑ α ∈ P.support, monomial α (σ.rep (P.coeff α))
def card_abs_prod_le_lem (P : MvPolynomial ι σ.Q) (i : σ.I) : MvPolynomial ι ArtinGaloisStruct462 := MvPolynomial.map (Pi.evalRingHom (fun _ => ArtinGaloisStruct462) i) (mvpoly_poly_le_of_submodule_lem P)
open Classical in
theorem coeff_eq_zero_of_mvpoly_poly_lem_46 (P : MvPolynomial ι σ.Q) (i : σ.I) (α : ι →₀ ℕ) :
    (card_abs_prod_le_lem P i).coeff α = if P.coeff α = 0 then 0 else σ.rep (P.coeff α) i := by
  rw [card_abs_prod_le_lem, coeff_map, mvpoly_poly_le_of_submodule_lem]
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, ne_eq, ite_not]
  split_ifs <;> rfl
theorem mvpoly_poly_coeff_eventually_lem_2 (P : MvPolynomial ι σ.Q) (α : ι →₀ ℕ) : ∀ᶠ i in σ.U, σ.rep (P.coeff α) i = (card_abs_prod_le_lem P i).coeff α :=
  (σ.abs_iff_lem_24 (P.coeff α)).mono fun i h => by
    rw [coeff_eq_zero_of_mvpoly_poly_lem_46]
    split_ifs with e
    exacts [h.2 e, rfl]
theorem mvpoly_poly_eventually_lem_32 {P : MvPolynomial ι σ.Q} {δ : ℕ} (h : P.IsHomogeneous δ) (i : σ.I) : (card_abs_prod_le_lem P i).IsHomogeneous δ := fun α hα =>
  h fun e => hα (by rw [coeff_eq_zero_of_mvpoly_poly_lem_46, if_pos e])
theorem mvpoly_poly_eventually_lem_4 (P : MvPolynomial ι σ.Q) (y : ι → σ.Q) : ∀ᶠ i in σ.U, σ.rep (aeval y P) i = aeval (matrix_linear_le_lem_32 y i) (card_abs_prod_le_lem P i) := by
  have e : MvPolynomial.map (Germ.coeRingHom (σ.U : Filter σ.I)) (mvpoly_poly_le_of_submodule_lem P) = P := by
    rw [mvpoly_poly_le_of_submodule_lem, map_sum]
    exact (Finset.sum_congr rfl fun α _ => (map_monomial _ _ _).trans (congrArg _ (σ.artin_galois_eventually_lem_144 _))).trans P.as_sum.symm
  have e' := map_eval (Germ.coeRingHom (σ.U : Filter σ.I)) (fun j => σ.rep (y j)) (mvpoly_poly_le_of_submodule_lem P)
  rw [e, show (Germ.coeRingHom (σ.U : Filter σ.I) ∘ fun j => σ.rep (y j)) = y from funext fun j => σ.artin_galois_eventually_lem_144 _] at e'
  exact (σ.combinatorics_graph_iff_lem_24 e'.symm).mono fun i h => h.trans (map_eval (Pi.evalRingHom (fun _ => ArtinGaloisStruct462) i) _ _)
theorem artin_galois_iff_of_mvpoly_poly_lem [Finite ι] [Finite ι'] (Γ : Ideal (MvPolynomial (ι ⊕ ι') σ.Q)) : ∃ Z : σ.I → (ι → ArtinGaloisStruct462) → (ι' → ArtinGaloisStruct462) → Prop,
    ∀ v z, Γ ≤ polyIdealPrimeDef σ.Q (Sum.elim v z) ↔ ∀ᶠ i in σ.U, Z i (matrix_linear_le_lem_32 v i) (matrix_linear_le_lem_32 z i) := by
  obtain ⟨s, rfl⟩ : Γ.FG := IsNoetherian.noetherian Γ
  refine ⟨fun i v z => ∀ g ∈ s, aeval (Sum.elim v z) (card_abs_prod_le_lem g i) = 0, fun v z => ?_⟩
  rw [Ideal.span_le, eventually_all_finset]
  refine forall₂_congr fun g _ => (σ.combinatorics_graph_iff_lem_408 (a := aeval (Sum.elim v z) g) (b := 0)).trans (eventually_congr ?_)
  filter_upwards [mvpoly_poly_eventually_lem_4 g (Sum.elim v z), σ.combinatorics_graph_eventually_lem_28] with i a b
  rw [a, b, show matrix_linear_le_lem_32 (Sum.elim v z) i = Sum.elim (matrix_linear_le_lem_32 v i) (matrix_linear_le_lem_32 z i) from funext fun j => by cases j <;> rfl]

theorem artin_galois_eq_lem_1890 (D : CoreArithmeticNs228 σ) (j : Fin (D.M + 1)) : (D.F j).IsHomogeneous D.δ := fun α hα => by_contra fun e => hα (σ.combinatorics_graph_iff_lem_408.2 (by
  filter_upwards [D.lim j α, σ.combinatorics_graph_eventually_lem_28] with i a b
  rw [a, b]; exact by_contra fun h => e (D.prop_fld_1646 i j h)))
theorem mvpoly_poly_eventually_lem_22 (D : CoreArithmeticNs228 σ) (y : Fin (D.M + 1) → σ.Q) : ∀ᶠ i in σ.U, matrix_linear_le_lem_32 (matrix_linear_exists_lem_20 D.F y) i = matrix_linear_exists_lem_20 (D.f i) (matrix_linear_le_lem_32 y i) := by
  filter_upwards [eventually_all.2 fun j => mvpoly_poly_eventually_lem_4 (D.F j) y, eventually_all.2 fun j => (eventually_all_finite
    (Finsupp.finite_of_nat_weight_le (1 : Fin (D.M + 1) → ℕ) (fun _ => one_ne_zero) D.δ)).2 fun α _ =>
      (D.lim j α).and (mvpoly_poly_coeff_eventually_lem_2 (D.F j) α)] with i a b
  refine funext fun j => (a j).trans (congrArg _ (MvPolynomial.ext _ _ fun α => by_contra fun e => ?_))
  refine e ((b j α (le_of_eq (by_contra fun h => e ?_))).elim fun c d => d.symm.trans c)
  have c : (D.f i j).coeff α = 0 := by_contra fun c => h (D.prop_fld_1646 i j c)
  rw [c]; exact by_contra fun c => h (mvpoly_poly_eventually_lem_32 (artin_galois_eq_lem_1890 D j) i c)

def absDef_436 (t : σ.I → ArtinGaloisStruct462 ≃ₐ[ℚ] ArtinGaloisStruct462) : σ.Q →+* σ.Q where
  toFun a := ((fun i => t i (σ.rep a i) : σ.I → ArtinGaloisStruct462) : σ.Q)
  map_one' := Germ.coe_eq.2 (σ.artin_galois_eventually_lem_120.mono fun i h => (congrArg (t i) h).trans (map_one _))
  map_zero' := Germ.coe_eq.2 (σ.combinatorics_graph_eventually_lem_28.mono fun i h => (congrArg (t i) h).trans (map_zero _))
  map_mul' a b := Germ.coe_eq.2 ((σ.combinatorics_graph_eventually_lem_20 a b).mono fun i h => (congrArg (t i) h).trans (map_mul _ _ _))
  map_add' a b := Germ.coe_eq.2 ((σ.artin_galois_eventually_lem_68 a b).mono fun i h => (congrArg (t i) h).trans (map_add _ _ _))
theorem artin_galois_iff_lem_52 {a : σ.Q} : ArtinGaloisNs2632 a ↔ ∀ τ ∈ Set.range (absDef_436 (σ := σ)), τ a = a := by
  refine ⟨?_, fun h => ?_⟩
  · rintro h _ ⟨t, rfl⟩
    exact Eq.trans (Germ.coe_eq.2 (h.mono fun i ⟨q, e⟩ => by show t i _ = _; rw [e, map_ratCast])) (σ.artin_galois_eventually_lem_144 a)
  · refine (artin_galois_eventually_lem_82 (φ := fun i (t : ArtinGaloisStruct462 ≃ₐ[ℚ] ArtinGaloisStruct462) => t (σ.rep a i) = σ.rep a i) fun t =>
      Germ.coe_eq.1 ((h _ ⟨t, rfl⟩).trans (σ.artin_galois_eventually_lem_144 a).symm)).mono fun i h => ?_
    obtain ⟨q, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 h
    exact ⟨q, e.symm.trans (eq_ratCast _ q)⟩

theorem artin_galois_mem_lem_26 (D : CoreArithmeticNs228 σ) {y : Fin (D.M + 1) → σ.Q} (h0 : y ≠ 0) (h1 : D.I ≤ polyIdealPrimeDef σ.Q y)
    (h2 : ∀ᶠ i in σ.U, CoreArithmeticNs170 ArtinGaloisStruct462 (matrix_linear_exists_lem_20 (D.f i)) (matrix_linear_le_lem_32 y i)) {c : σ.Q} (hc : c ≠ 0) (h3 : ∀ j, ArtinGaloisNs2632 (c * y j)) : c • y ∈ D.P := by
  refine ⟨smul_ne_zero hc h0, artin_galois_le_of_mvpoly_poly_lem_74 D.hom (fun _ _ h _ => h1 h) c, h3, ?_⟩
  filter_upwards [h2, mvpoly_poly_eventually_lem_44 c y, σ.abs_iff_lem_24 c] with i a b d
  show CoreArithmeticNs170 ArtinGaloisStruct462 (matrix_linear_exists_lem_20 (D.f i)) (matrix_linear_le_lem_32 (c • y) i)
  rw [b]; exact a.smul (artin_galois_eq_lem_66 (D.prop_fld_1646 i)) fun e => hc (d.1 e)

theorem norm_integral_eq_of_measurable_lem : MatrixLinearNs2598 := fun σ D => by
  obtain ⟨L, _, _, x, hx, -⟩ := mvpoly_poly_eq_zero_lem_108 D.I D.prime
  have e := ideal_eq_lem_316.trans hx
  have hδ : D.δ ≠ 0 := (zero_lt_two.trans_le D.two).ne'
  have hd : ∀ G ∉ D.I, ∃ p ∈ D.P, aeval p G ≠ 0 := fun G hG => by_contra fun hn => hG (by
    rw [← sum_homogeneousComponent G]
    refine sum_mem fun m _ => by_contra fun a => ?_
    obtain ⟨p, hp, b⟩ := D.dense _ m (homogeneousComponent_isHomogeneous m G) a
    have := poly_eq_of_mvpoly_lem_94 (x := p) (G := G) (H := 0) (β := 0) (Set.infinite_range_of_injective
      (f := fun n : ℕ => ((n + 1 : ℕ) : σ.Q)) (Nat.cast_injective.comp Nat.succ_injective)) (by
        rintro _ ⟨n, rfl⟩
        rw [zero_mul]
        exact by_contra fun c => hn ⟨_, artin_galois_mem_lem_26 D.toCoreArithmeticNs228 hp.1 hp.2.1 hp.2.2.2 (Nat.cast_ne_zero.2 n.succ_ne_zero) fun j =>
          artin_galois_iff_lem_52.2 fun τ hτ => by rw [map_mul, map_natCast, artin_galois_iff_lem_52.1 (hp.2.2.1 j) τ hτ], c⟩)
    exact b ((mvpoly_poly_coeff_mem_lem_20 G m).symm.trans (by rw [this]; simp)))
  obtain ⟨l, hl⟩ : ∃ l, up σ.Q x l ≠ 0 := by
    obtain ⟨p, hp, -⟩ := hd 1 ((Ideal.ne_top_iff_one _).1 D.prime.ne_top)
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hp.1
    exact ⟨l, fun h => hl ((aeval_X p l).symm.trans (hp.2.1 (e.le ((aeval_X _ l).trans h))))⟩
  obtain ⟨C⟩ := polynomial_rings_iff_lem_290 (Set.range (absDef_436 (σ := σ))) (Y := D.P) hδ artin_galois_eq_lem_4580 (by rw [e]; exact D.hom) hl (artin_galois_eq_lem_1890 D.toCoreArithmeticNs228)
    (by rw [e]; exact D.maps) (by rw [e]; exact D.nd) (by rw [e]; exact D.dim) (by rw [e]; exact fun p hp => hp.2.1)
    (by rw [e]; exact hd) fun p hp τ hτ => ⟨fun i => artin_galois_iff_lem_52.1 (hp.2.2.1 i) τ hτ, by
      obtain ⟨c, hc⟩ := D.artin_galois_exists_of_submodule_lem p hp
      exact ⟨c, fun h => hc.1 (by rw [h, zero_smul]), fun i => artin_galois_iff_lem_52.1 (hc.2.2.1 i) τ hτ⟩⟩
  let E : CoreArithmeticNs228 σ := ⟨C.N, D.δ, D.two, fun i j => card_abs_prod_le_lem (C.G j) i, fun i j => mvpoly_poly_eventually_lem_32 (C.prop_fld_2126 j) i, C.G, fun j α => mvpoly_poly_coeff_eventually_lem_2 _ α, C.I,
    C.prime, C.hom, C.maps, C.nd⟩
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := artin_galois_iff_of_mvpoly_poly_lem C.Γ
  have hZ' : ∀ v z, (∀ᶠ i in σ.U, Z i (v i) (z i)) → C.Γ ≤ polyIdealPrimeDef σ.Q (Sum.elim (artinGaloisDef_1108 v) (artinGaloisDef_1108 z)) := fun v z h => (IsConvexMeasureExistsPred82 _ _).2 (by
    filter_upwards [h, artin_galois_eventually_lem_110 v, artin_galois_eventually_lem_110 z] with i a b c
    rwa [b, c])
  have matrix_linear_mem_lem_1776 := artin_galois_eventually_lem_82 (φ := fun i (u : _ × _) => Z i u.1 u.2 → Z i (matrix_linear_exists_lem_20 (D.f i) u.1) (matrix_linear_exists_lem_20 (E.f i) u.2)) fun u =>
    Ultrafilter.eventually_imp.2 fun h => by
      filter_upwards [(IsConvexMeasureExistsPred82 _ _).1 (C.step _ _ (hZ' _ _ h)), mvpoly_poly_eventually_lem_22 D.toCoreArithmeticNs228 (artinGaloisDef_1108 fun i => (u i).1), mvpoly_poly_eventually_lem_22 E (artinGaloisDef_1108 fun i => (u i).2),
        artin_galois_eventually_lem_110 fun i => (u i).1, artin_galois_eventually_lem_110 fun i => (u i).2] with i a b c d d'
      rw [← d, ← d', ← b, ← c]; exact a
  have matrix_linear_ne_zero_lem_38 := artin_galois_eventually_lem_82 (φ := fun i (u : _ × _ × ArtinGaloisStruct462) => u.2.2 ≠ 0 ∧ Z i u.1 u.2.1 → Z i (u.2.2 • u.1) (u.2.2 ^ C.r • u.2.1)) fun u =>
    Ultrafilter.eventually_imp.2 fun h => by
      obtain ⟨c, hc⟩ : ∃ c : σ.Q, ∀ᶠ i in σ.U, σ.rep c i = (u i).2.2 := ⟨_, σ.artin_galois_iff_lem_880 fun i => (u i).2.2⟩
      obtain ⟨i, a, b, d⟩ := (h.and (hc.and (σ.abs_iff_lem_24 c))).exists
      filter_upwards [(IsConvexMeasureExistsPred82 _ _).1 (C.scale _ _ c (fun e => a.1 (b.symm.trans (d.2 e))) (hZ' _ _ (h.mono fun _ h => h.2))),
        mvpoly_poly_eventually_lem_44 c (artinGaloisDef_1108 fun i => (u i).1), mvpoly_poly_eventually_lem_44 (c ^ C.r) (artinGaloisDef_1108 fun i => (u i).2.1), artin_galois_eventually_lem_110 fun i => (u i).1,
        artin_galois_eventually_lem_110 fun i => (u i).2.1, hc, σ.artin_galois_eventually_lem_54 c C.r] with i a b c d d' f g
      rwa [b, c, d, d', g, f] at a
  have matrix_linear_mem_lem_616 := artin_galois_eventually_lem_82 (φ := fun i (u : _ × (ℕ → _)) => (∀ n, Z i u.1 (u.2 n)) → ¬ Function.Injective u.2) fun u =>
    Ultrafilter.eventually_imp.2 fun h => by
      obtain ⟨a, b, h1, h2⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => artinGaloisDef_1108 fun i => (u i).2 n)
        (fun n => hZ' _ _ (h.mono fun _ h => h n)) (C.fin (artinGaloisDef_1108 fun i => (u i).1))
      filter_upwards [artin_galois_eventually_lem_110 fun i => (u i).2 a, artin_galois_eventually_lem_110 fun i => (u i).2 b] with i c d f
      exact h1.ne (f (c.symm.trans ((congrArg (matrix_linear_le_lem_32 · i) h2).trans d)))
  refine ⟨⟨E, D.κ, D.pos, C.dim, fun y hy => ?_, fun G _ _ hG => ?_⟩, C.lin, C.tendsto_eq_lem_400⟩
  · have a0 : matrix_linear_exists_lem_20 C.G y ≠ 0 := fun h => hy.1 (C.nd y hy.2.1 h)
    obtain ⟨l, hl⟩ := Function.ne_iff.1 a0
    replace hl : aeval y (C.G l) ≠ 0 := hl
    refine ⟨_, artin_galois_mem_lem_26 E a0 (fun P hP => (aeval_bind₁ y C.G P).symm.trans (hy.2.1 (C.maps P hP))) ?_ (inv_ne_zero hl) fun j =>
      artin_galois_iff_lem_52.2 fun τ hτ => ?_⟩
    · filter_upwards [hy.2.2.2, mvpoly_poly_eventually_lem_22 E y] with i a b
      exact b ▸ CoreArithmeticNs170.matrix_linear_exists_lem_20 (artin_galois_eq_lem_66 (E.prop_fld_1646 i)) a
    · have := prime_iff_lem_40.1 (hy.2.1 (C.twist τ hτ j l))
      have s := mvpoly_poly_eq_lem_416 τ τ (fun _ => rfl) fun i => artin_galois_iff_lem_52.1 (hy.2.2.1 i) τ hτ
      rw [map_sub, map_mul, map_mul, ← s, ← s, sub_eq_zero] at this
      rw [inv_mul_eq_div, map_div₀, div_eq_div_iff ((map_ne_zero τ).2 hl) hl]
      exact this.trans (mul_comm _ _)
  · obtain ⟨p, hp, z, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := C.dense (G * X 0) fun h => (C.prime.mem_or_mem h).elim hG fun h =>
      X_ne_zero _ (C.lin _ h (isHomogeneous_X _ _))
    rw [map_mul, aeval_X, mul_ne_zero_iff] at polynomial_rings_le_lem_1128
    refine ⟨z, ⟨Function.ne_iff.2 ⟨0, polynomial_rings_le_lem_1128.2⟩, a2, fun j => artin_galois_iff_lem_52.2 fun τ hτ => a3 τ hτ j, ?_⟩, polynomial_rings_le_lem_1128.1⟩
    filter_upwards [hp.2.2.2, (IsConvexMeasureExistsPred82 _ _).1 a1, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616] with i mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 core_arithmetic_le_lem_4402
    exact CoreArithmeticNs170.lift (artin_galois_eq_lem_66 (D.prop_fld_1646 i)) mvpoly_poly_eq_lem_1986 hδ (fun v z => polynomial_rings_eq_lem_3516 (v, z)) (fun v z c hc h => polynomial_rings_exists_lem_690 (v, z, c) ⟨hc, h⟩)
      (fun v => by_contra fun h => core_arithmetic_le_lem_4402 (v, fun n => (Set.Infinite.natEmbedding _ h n).1)
        (fun n => (Set.Infinite.natEmbedding _ h n).2) (Subtype.val_injective.comp (Set.Infinite.natEmbedding _ h).injective)) polynomial_rings_eq_lem_4406

end
end MatrixLinearNs2160.ArtinGaloisNs2462
