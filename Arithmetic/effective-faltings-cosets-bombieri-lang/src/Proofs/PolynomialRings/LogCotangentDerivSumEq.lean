module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsIffPart3
public import Proofs.PolynomialRings.PolynomialRingsNs1744PolynomialRings992

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

private theorem deriv_sum_eq_of_mvpoly_poly_lem_74 {R : Type} [CommRing R] [Algebra k R] (ξ val_fld_48 : Fin (r + 1) → R)
    (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (fun m => inl (ξ m) + inr (val_fld_48 m) : Fin (r + 1) → DualNumber R) p =
      inl (aeval ξ p) + inr (∑ n, aeval ξ (pderiv n p) * val_fld_48 n) := by
  induction p using MvPolynomial.induction_on with
  | C a => ext <;> simp [algebraMap_eq_inl']
  | add p q hp hq => rw [map_add, hp, hq]; ext <;> simp [Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    rw [map_mul, hp, aeval_X]
    ext
    · simp
    · simp only [snd_mul, snd_add, snd_inl, snd_inr, fst_add, fst_inl, fst_inr, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, Derivation.leibniz, pderiv_X, Pi.single_apply, map_add, map_mul, aeval_X, add_zero, zero_add,
        apply_ite (aeval ξ), map_zero, map_one, mul_add, add_mul, Finset.sum_add_distrib, ite_mul, mul_ite, one_mul,
        zero_mul, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]
      rw [add_comm]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun x _ => by ring)

namespace PolynomialRingsNs1118
variable {T : PolynomialRingsNs1094 ρ} {t : ℕ} {E : PolynomialRingsNs1118 T t}

private def polynomialRingsDef_534 {R : Type} [CommRing R] (w : R) : (DualNumber R)ˣ where
  val := inl 1 + inr w
  inv := inl 1 - inr w
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

private def polynomialRingsDef_266 (R : Type) [CommRing R] [Algebra k R] (w : R) : DualNumber k →ₐ[k] DualNumber R :=
  PolynomialRingsNs1744.matrixLinearDef_838 ((Algebra.ofId k R).comp (fstHom k k k)) (fun u => algebraMap k R u.snd * w)
    (fun a b => by simp [add_mul]) (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl'])

private theorem polynomial_rings_eq_lem_7270 (R : Type) [CommRing R] [Algebra k R] (w : R) (u : DualNumber k) :
    polynomialRingsDef_266 R w u = inl (algebraMap k R u.fst) + inr (algebraMap k R u.snd * w) := rfl

private theorem polynomial_rings_prop_lem_1766 (R : Type) [CommRing R] [Algebra k R] (w : R) :
    Units.map (polynomialRingsDef_266 (k := k) R w : DualNumber k →* DualNumber R) (polynomialRingsDef_534 (1 : k)) = polynomialRingsDef_534 w := by
  apply Units.ext
  ext <;> simp [polynomialRingsDef_534, polynomial_rings_eq_lem_7270]

private theorem polynomial_rings_eq_lem_2032 {R : Type} [CommRing R] [Algebra k R] (u : (DualNumber R)ˣ) :
    u / Units.map (((inlAlgHom k R R).comp (fstHom k R R) : DualNumber R →ₐ[k] DualNumber R) :
      DualNumber R →* DualNumber R) u =
      polynomialRingsDef_534 ((u : DualNumber R).snd * ((u⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst) := by
  apply Units.ext
  have hu : ((u⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst * (u : DualNumber R).fst = 1 := by
    rw [← fst_mul, Units.inv_mul, fst_one]
  rw [div_eq_mul_inv, Units.val_mul, Units.coe_map_inv]
  ext
  · simp [polynomialRingsDef_534]; linear_combination hu
  · simp [polynomialRingsDef_534, mul_comm]

private theorem polynomial_rings_eq_lem_3646 {R : Type} [CommRing R] (ε : Option (Fin t × Bool)) :
    absDef_584 (1 : Fin t → Rˣ) ε = 1 := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [absDef_584]

namespace PolynomialRingsNs66
variable (D : E.PolynomialRingsNs66) {n : ℕ} {ρ' : Fin n → MvPolynomial (Fin (cardDef_44 r t + 1)) k}

private theorem polynomial_rings_prop_lem_36 {R : Type} [CommRing R] [Algebra k R] (b : Fin (r + 1))
    (x : {x : Fin (r + 1) → R // x b = 1 ∧ ∀ i, aeval x (ρ i) = 0}) (u : Fin t → Rˣ) :
    D.ArtinGaloisNs1958 (D.sec b R x + E.convexMeasureDef_208 (.ofMul u)) ((index r t).symm (b, b, none)) (D.combinatorics_graph_eq_of_finrank_lem b x.1 u) := by
  refine ⟨Or.inl (by simp [IsPolynomialRingsIffPred10]), ?_⟩
  have hidx : (index r t ((index r t).symm (b, b, none))).1 = b := by simp
  have key : ∀ (b' : Fin (r + 1)) (hb : b' = b) (h' : x.1 b' = 1 ∧ ∀ i, aeval x.1 (ρ i) = 0),
      D.sec b R x = D.sec b' R ⟨x.1, h'⟩ := by
    rintro _ rfl _; rfl
  have hat : T.ArtinGaloisNs1958 (E.proj (D.sec b R x + E.convexMeasureDef_208 (.ofMul u))) (index r t ((index r t).symm (b, b, none))).1 x.1 := by
    rw [hidx, map_add, (E.exact _).2 ⟨_, rfl⟩, add_zero]
    exact D.prop_fld_1938 b R x
  refine ⟨x.1, u, hat, congrArg (· + _) (key _ hidx _), ?_⟩
  rw [hidx]

private theorem polynomial_rings_eq_lem_7000 (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R] (x : Fin (r + 1) → R)
    (m : Fin (cardDef_44 r t + 1)) :
    D.combinatorics_graph_eq_of_finrank_lem b x 1 m = aeval x (X (index r t m).2.1 * D.H b (index r t m).1 (index r t m).2.2) := by
  simp [combinatorics_graph_eq_of_finrank_lem, polynomial_rings_eq_lem_3646]

private theorem polynomial_rings_eq_lem_586 (hT : ∀ j, T.IsChart j) (hV : D.WittSubspaceVanishingNs2 ρ') (hC : D.CutOutInWeight ρ')
    {o : Fin (cardDef_44 r t + 1)} {e : Fin (cardDef_44 r t + 1) → k}
    (h0 : (D.group hT hV hC).ArtinGaloisNs1958 (0 : E.ArtinGaloisNs1088 k) o e) (j : Fin t) :
    ∃ κ : Fin (cardDef_44 r t + 1) → k, (D.group hT hV hC).ArtinGaloisNs1958
      (E.convexMeasureDef_208 (.ofMul (Pi.mulSingle j (polynomialRingsDef_534 (1 : k))))) o fun a => inl (e a) + inr (κ a) := by
  set G := D.group hT hV hC
  have h1 : (fun i => Units.map (fstHom k k k : DualNumber k →* k) ((Pi.mulSingle j (polynomialRingsDef_534 (1 : k)) : Fin t → (DualNumber k)ˣ) i)) = 1 := by
    funext i
    by_cases hij : i = j
    · subst hij; apply Units.ext; simp [polynomialRingsDef_534]
    · simp [Pi.mulSingle_apply, hij]
  have hz : E.map (fstHom k k k) (E.convexMeasureDef_208 (.ofMul (Pi.mulSingle j (polynomialRingsDef_534 (1 : k))))) = 0 := by
    rw [E.prop_fld_874, h1, ofMul_one, map_zero]
  have h_deriv_hyp_28 : G.ArtinGaloisNs1958 (G.map (fstHom k k k) (E.convexMeasureDef_208 (.ofMul (Pi.mulSingle j (polynomialRingsDef_534 (1 : k)))))) o e := by
    change G.ArtinGaloisNs1958 (E.map (fstHom k k k) _) o e
    rw [hz]; exact h0
  obtain ⟨y, hy⟩ := PolynomialRingsNs1744.matrix_linear_exists_of_surj_lem_6 G (fstHom k k k) (fun u => ⟨inl u, rfl⟩)
    (fun s hs => PolynomialRingsNs1744.matrix_linear_prop_lem_616 hs) _ ⟨e, h_deriv_hyp_28⟩
  have hfst := PolynomialRingsNs1744.matrix_linear_eq_lem_7070 G (G.abelian_heights_iff_lem_144 (fstHom k k k) hy) h_deriv_hyp_28
  refine ⟨fun a => (y a).snd, PolynomialRingsNs1744.tensor_liouville_eq_lem_584 G hy (funext fun a => ?_)⟩
  have := congrFun hfst a
  ext <;> simp_all

private theorem polynomial_rings_prop_lem_564 (hT : ∀ j, T.IsChart j) (hV : D.WittSubspaceVanishingNs2 ρ') (hC : D.CutOutInWeight ρ')
    {o : Fin (cardDef_44 r t + 1)} {e : Fin (cardDef_44 r t + 1) → k}
    (h0 : (D.group hT hV hC).ArtinGaloisNs1958 (0 : E.ArtinGaloisNs1088 k) o e) {κ : Fin t → Fin (cardDef_44 r t + 1) → k}
    (hκ : ∀ j, (D.group hT hV hC).ArtinGaloisNs1958 (E.convexMeasureDef_208 (.ofMul (Pi.mulSingle j (polynomialRingsDef_534 (1 : k))))) o
      fun a => inl (e a) + inr (κ j a))
    {R : Type} [CommRing R] [Algebra k R] (w : Fin t → R) :
    (D.group hT hV hC).ArtinGaloisNs1958 (E.convexMeasureDef_208 (.ofMul fun i => polynomialRingsDef_534 (w i))) o
      fun a => inl (algebraMap k R (e a)) + inr (∑ j, algebraMap k R (κ j a) * w j) := by
  set G := D.group hT hV hC
  have ht := PolynomialRingsNs1744.polynomial_rings_eq_lem_1612 G h0
  have key : ∀ s : Finset (Fin t), G.ArtinGaloisNs1958 (E.convexMeasureDef_208 (.ofMul fun i => if i ∈ s then polynomialRingsDef_534 (w i) else 1)) o
      fun a => inl (algebraMap k R (e a)) + inr (∑ j ∈ s, algebraMap k R (κ j a) * w j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, if_false, Finset.sum_empty]
      rw [show (Additive.ofMul fun _ : Fin t => (1 : (DualNumber R)ˣ)) = 0 from ofMul_one, map_zero]
      exact PolynomialRingsNs1744.tensor_liouville_eq_lem_584 G (PolynomialRingsNs1744.matrix_linear_eq_lem_2198 G h0 _) (funext fun a => by ext <;> simp [algebraMap_eq_inl'])
    | insert j s hj ih =>
      have hsplit : (fun i => if i ∈ insert j s then polynomialRingsDef_534 (w i) else 1) =
          (fun i => if i ∈ s then polynomialRingsDef_534 (w i) else 1) *
            fun i => Units.map (polynomialRingsDef_266 (k := k) R (w j) : DualNumber k →* DualNumber R) ((Pi.mulSingle j (polynomialRingsDef_534 (1 : k)) : Fin t → (DualNumber k)ˣ) i) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [hj, polynomial_rings_prop_lem_1766]
        · simp [hij, Pi.mulSingle_apply]
      rw [hsplit, ofMul_mul, map_add, ← E.prop_fld_874]
      have h2 := PolynomialRingsNs1744.tensor_liouville_eq_lem_584 G (G.abelian_heights_iff_lem_144 (polynomialRingsDef_266 (k := k) R (w j)) (hκ j))
        (funext fun a => by simp [polynomial_rings_eq_lem_7270] :
          (fun a => polynomialRingsDef_266  (k := k) R (w j) (inl (e a) + inr (κ j a))) =
            fun a => inl (algebraMap k R (e a)) + inr (algebraMap k R (κ j a) * w j))
      exact PolynomialRingsNs1744.tensor_liouville_eq_lem_584 G (ht R _ _ _ _ ih h2) (funext fun a => by rw [Finset.sum_insert hj, add_comm (algebraMap k R (κ j a) * w j)])
  have := key Finset.univ
  simp only [Finset.mem_univ, if_true] at this
  exact this

theorem schemes_curves_exists_lem_292 (hT : ∀ j, T.IsChart j) (hV : D.WittSubspaceVanishingNs2 ρ') (hC : D.CutOutInWeight ρ') {o : Fin (cardDef_44 r t + 1)}
    {e : Fin (cardDef_44 r t + 1) → k} (h0 : (D.group hT hV hC).ArtinGaloisNs1958 (0 : E.ArtinGaloisNs1088 k) o e)
    {c : Fin (cardDef_44 r t + 1) → Fin (cardDef_44 r t + 1) → Fin (cardDef_44 r t + 1) →
      MvPolynomial (Fin (cardDef_44 r t + 1)) k}
    (h_exists_hyp_124 : (D.group hT hV hC).IsMvpolyPolyPropPred142 o e c) (a : Fin (cardDef_44 r t + 1)) (l : Fin (r + 1)) :
    ∃ (P : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (κ : Fin t → k),
      ∀ (R : Type) [CommRing R] [Algebra k R] (ξ val_fld_48 : Fin (r + 1) → R) (U : Fin t → (DualNumber R)ˣ),
        ξ l = 1 → val_fld_48 l = 0 → (∀ i, aeval (fun m => inl (ξ m) + inr (val_fld_48 m) : Fin (r + 1) → DualNumber R) (ρ i) = 0) →
        ∑ m, aeval (fun m => (D.combinatorics_graph_eq_of_finrank_lem l (fun m => inl (ξ m) + inr (val_fld_48 m)) U m).fst)
            (c a ((index r t).symm (l, l, none)) m) * (D.combinatorics_graph_eq_of_finrank_lem l (fun m => inl (ξ m) + inr (val_fld_48 m)) U m).snd =
          ∑ m, aeval ξ (P m) * val_fld_48 m +
            ∑ j, algebraMap k R (κ j) * ((U j : DualNumber R).snd * (((U j)⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst) := by
  choose κ hκ using fun j => polynomial_rings_eq_lem_586 D hT hV hC h0 j
  set G := D.group hT hV hC
  set c0 := (index r t).symm (l, l, none)
  set Y : Fin (cardDef_44 r t + 1) → MvPolynomial (Fin (r + 1)) k :=
    fun m => X (index r t m).2.1 * D.H l (index r t m).1 (index r t m).2.2 with hY
  refine ⟨fun n => ∑ m, bind₁ Y (c a c0 m) * pderiv n (Y m), fun j => κ j a, ?_⟩
  intro R _ _ ξ val_fld_48 U hl hl' hρ
  set core_arithmetic_eq_zero_lem_944 : Fin (r + 1) → DualNumber R := fun m => inl (ξ m) + inr (val_fld_48 m) with h_step_hyp_35592
  have hxd : core_arithmetic_eq_zero_lem_944 l = 1 ∧ ∀ i, aeval core_arithmetic_eq_zero_lem_944 (ρ i) = 0 := ⟨by simp [core_arithmetic_eq_zero_lem_944, hl, hl'], hρ⟩
  let π : DualNumber R →ₐ[k] DualNumber R := (inlAlgHom k R R).comp (fstHom k R R)
  have hπ : ∀ v, π v = inl v.fst := fun v => rfl
  have h_cont_hyp_126 : ∀ u : Fin t → (DualNumber R)ˣ, G.ArtinGaloisNs1958 (D.sec l _ ⟨core_arithmetic_eq_zero_lem_944, hxd⟩ + E.convexMeasureDef_208 (.ofMul u) -
      E.map π (D.sec l _ ⟨core_arithmetic_eq_zero_lem_944, hxd⟩ + E.convexMeasureDef_208 (.ofMul u))) o fun a => inl (algebraMap k R (e a)) +
        inr (∑ m, aeval (fun m => (D.combinatorics_graph_eq_of_finrank_lem l core_arithmetic_eq_zero_lem_944 u m).fst) (c a c0 m) * (D.combinatorics_graph_eq_of_finrank_lem l core_arithmetic_eq_zero_lem_944 u m).snd) := by
    intro u
    have hP := polynomial_rings_prop_lem_36 D l ⟨core_arithmetic_eq_zero_lem_944, hxd⟩ u
    refine h_exists_hyp_124 R c0 _ _ _ _ (PolynomialRingsNs1744.tensor_liouville_eq_lem_584 G hP (funext fun m => (inl_fst_add_inr_snd_eq _).symm)) ?_
    exact PolynomialRingsNs1744.tensor_liouville_eq_lem_584 G (G.abelian_heights_iff_lem_144 π hP) (funext fun m => hπ _)
  have h1 := h_cont_hyp_126 U
  have hS := h_cont_hyp_126 1
  rw [ofMul_one, map_zero, add_zero] at hS
  have hB : G.ArtinGaloisNs1958 (E.convexMeasureDef_208 (.ofMul U) - E.map π (E.convexMeasureDef_208 (.ofMul U))) o fun a => inl (algebraMap k R (e a)) +
      inr (∑ j, algebraMap k R (κ j a) *
        ((U j : DualNumber R).snd * (((U j)⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst)) := by
    have hU : E.convexMeasureDef_208 (.ofMul U) - E.map π (E.convexMeasureDef_208 (.ofMul U)) = E.convexMeasureDef_208 (.ofMul fun i =>
        polynomialRingsDef_534 ((U i : DualNumber R).snd * (((U i)⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst)) := by
      rw [E.prop_fld_874, ← map_sub, ← ofMul_div]
      congr 1
      congr 1
      funext i
      rw [Pi.div_apply]
      exact polynomial_rings_eq_lem_2032 (U i)
    rw [hU]
    exact polynomial_rings_prop_lem_564 D hT hV hC h0 hκ _
  have hsum := PolynomialRingsNs1744.polynomial_rings_eq_lem_1612 G h0 R _ _ _ _ hS hB
  have heq : D.sec l _ ⟨core_arithmetic_eq_zero_lem_944, hxd⟩ + E.convexMeasureDef_208 (.ofMul U) - E.map π (D.sec l _ ⟨core_arithmetic_eq_zero_lem_944, hxd⟩ + E.convexMeasureDef_208 (.ofMul U)) =
      (D.sec l _ ⟨core_arithmetic_eq_zero_lem_944, hxd⟩ - E.map π (D.sec l _ ⟨core_arithmetic_eq_zero_lem_944, hxd⟩)) +
        (E.convexMeasureDef_208 (.ofMul U) - E.map π (E.convexMeasureDef_208 (.ofMul U))) := by
    rw [map_add]; abel
  have h2 := congrArg TrivSqZeroExt.snd
    (congrFun (PolynomialRingsNs1744.matrix_linear_eq_lem_7070 G h1 ((congrArg (fun P => G.ArtinGaloisNs1958 P o _) heq).mpr hsum)) a)
  simp only [snd_add, snd_inl, snd_inr, zero_add] at h2
  rw [h2]
  congr 1
  have hc : ∀ m, D.combinatorics_graph_eq_of_finrank_lem l core_arithmetic_eq_zero_lem_944 1 m = inl (aeval ξ (Y m)) + inr (∑ n, aeval ξ (pderiv n (Y m)) * val_fld_48 n) :=
    fun m => by rw [polynomial_rings_eq_lem_7000, deriv_sum_eq_of_mvpoly_poly_lem_74]
  have hb : ∀ p, aeval (fun m => aeval ξ (Y m)) p = aeval ξ (bind₁ Y p) := fun p => (aeval_bind₁ _ _ _).symm
  simp only [hc, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add, hb]
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end PolynomialRingsNs66
end PolynomialRingsNs1118
end Corollaries.LogCotangent
