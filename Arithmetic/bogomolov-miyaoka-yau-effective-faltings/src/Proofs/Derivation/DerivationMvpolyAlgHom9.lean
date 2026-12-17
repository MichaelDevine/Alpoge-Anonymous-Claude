module
public import Proofs.MvPolynomial.MvpolyIdealRingHom33
public import Proofs.MvPolynomial.MvpolyAlgHom3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open Module MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

private theorem aeval_of_mvpoly_lem_38 {R : Type} [CommRing R] [Algebra k R] (ξ aux_sym_444 : Fin (r + 1) → R)
    (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (fun m => inl (ξ m) + inr (aux_sym_444 m) : Fin (r + 1) → DualNumber R) p =
      inl (aeval ξ p) + inr (∑ n, aeval ξ (pderiv n p) * aux_sym_444 n) := by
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

namespace AuxNs3328
variable {T : AuxNs3260 ρ} {t : ℕ} {E : AuxNs3328 T t}

private def auxDef_5942 {R : Type} [CommRing R] (w : R) : (DualNumber R)ˣ where
  val := inl 1 + inr w
  inv := inl 1 - inr w
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

private def algHomDef_48 (R : Type) [CommRing R] [Algebra k R] (w : R) : DualNumber k →ₐ[k] DualNumber R :=
  AuxNs5208.algHomDef_150 ((Algebra.ofId k R).comp (fstHom k k k)) (fun u => algebraMap k R u.snd * w)
    (fun a b => by simp [add_mul]) (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl'])

private theorem alg_hom_eq_lem_406 (R : Type) [CommRing R] [Algebra k R] (w : R) (u : DualNumber k) :
    algHomDef_48 R w u = inl (algebraMap k R u.fst) + inr (algebraMap k R u.snd * w) := rfl

private theorem aux_eq_lem_14603 (R : Type) [CommRing R] [Algebra k R] (w : R) :
    Units.map (algHomDef_48 (k := k) R w : DualNumber k →* DualNumber R) (auxDef_5942 (1 : k)) = auxDef_5942 w := by
  apply Units.ext
  ext <;> simp [auxDef_5942, alg_hom_eq_lem_406]

private theorem alg_hom_lem_65 {R : Type} [CommRing R] [Algebra k R] (u : (DualNumber R)ˣ) :
    u / Units.map (((inlAlgHom k R R).comp (fstHom k R R) : DualNumber R →ₐ[k] DualNumber R) :
      DualNumber R →* DualNumber R) u =
      auxDef_5942 ((u : DualNumber R).snd * ((u⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst) := by
  apply Units.ext
  have hu : ((u⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst * (u : DualNumber R).fst = 1 := by
    rw [← fst_mul, Units.inv_mul, fst_one]
  rw [div_eq_mul_inv, Units.val_mul, Units.coe_map_inv]
  ext
  · simp [auxDef_5942]; linear_combination hu
  · simp [auxDef_5942, mul_comm]

private theorem eq_of_option_lem_37 {R : Type} [CommRing R] (ε : Option (Fin t × Bool)) :
    aux_sym_10923 (1 : Fin t → Rˣ) ε = 1 := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [aux_sym_10923]

namespace AuxNs260
variable (D : E.AuxNs260) {n : ℕ} {ρ' : Fin n → MvPolynomial (Fin (cardDef_61 r t + 1)) k}

private theorem of_aeval_lem {R : Type} [CommRing R] [Algebra k R] (b : Fin (r + 1))
    (x : {x : Fin (r + 1) → R // x b = 1 ∧ ∀ i, aeval x (ρ i) = 0}) (u : Fin t → Rˣ) :
    D.aux_sym_6738 (D.sec b R x + E.aux_sym_2624 (.ofMul u)) ((index r t).symm (b, b, none)) (D.aux_sym_313 b x.1 u) := by
  refine ⟨Or.inl (by simp [auxDef_2129]), ?_⟩
  have hidx : (index r t ((index r t).symm (b, b, none))).1 = b := by simp
  have key : ∀ (b' : Fin (r + 1)) (hb : b' = b) (h' : x.1 b' = 1 ∧ ∀ i, aeval x.1 (ρ i) = 0),
      D.sec b R x = D.sec b' R ⟨x.1, h'⟩ := by
    rintro _ rfl _; rfl
  have hat : T.aux_sym_6738 (E.proj (D.sec b R x + E.aux_sym_2624 (.ofMul u))) (index r t ((index r t).symm (b, b, none))).1 x.1 := by
    rw [hidx, map_add, (E.exact _).2 ⟨_, rfl⟩, add_zero]
    exact D.fld_2431 b R x
  refine ⟨x.1, u, hat, congrArg (· + _) (key _ hidx _), ?_⟩
  rw [hidx]

private theorem aeval_eq_lem_151 (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R] (x : Fin (r + 1) → R)
    (m : Fin (cardDef_61 r t + 1)) :
    D.aux_sym_313 b x 1 m = aeval x (X (index r t m).2.1 * D.H b (index r t m).1 (index r t m).2.2) := by
  simp [aux_sym_313, eq_of_option_lem_37]

private theorem aux_exists_lem_50 (hT : ∀ j, T.AuxStruct170 j) (hV : D.AuxNs5088 ρ') (hC : D.AuxNs200 ρ')
    {o : Fin (cardDef_61 r t + 1)} {e : Fin (cardDef_61 r t + 1) → k}
    (h0 : (D.group hT hV hC).aux_sym_6738 (0 : E.aux_sym_3628 k) o e) (j : Fin t) :
    ∃ κ : Fin (cardDef_61 r t + 1) → k, (D.group hT hV hC).aux_sym_6738
      (E.aux_sym_2624 (.ofMul (Pi.mulSingle j (auxDef_5942 (1 : k))))) o fun a => inl (e a) + inr (κ a) := by
  set G := D.group hT hV hC
  have h1 : (fun i => Units.map (fstHom k k k : DualNumber k →* k) ((Pi.mulSingle j (auxDef_5942 (1 : k)) : Fin t → (DualNumber k)ˣ) i)) = 1 := by
    funext i
    by_cases hij : i = j
    · subst hij; apply Units.ext; simp [auxDef_5942]
    · simp [Pi.mulSingle_apply, hij]
  have hz : E.map (fstHom k k k) (E.aux_sym_2624 (.ofMul (Pi.mulSingle j (auxDef_5942 (1 : k))))) = 0 := by
    rw [E.alg_hom_fld_16, h1, ofMul_one, map_zero]
  have h_step_51736 : G.aux_sym_6738 (G.map (fstHom k k k) (E.aux_sym_2624 (.ofMul (Pi.mulSingle j (auxDef_5942 (1 : k)))))) o e := by
    change G.aux_sym_6738 (E.map (fstHom k k k) _) o e
    rw [hz]; exact h0
  obtain ⟨y, hy⟩ := AuxNs5208.exists_of_alg_hom_lem_10 G (fstHom k k k) (fun u => ⟨inl u, rfl⟩)
    (fun s hs => AuxNs5208.aux_lem_8716 hs) _ ⟨e, h_step_51736⟩
  have hfst := AuxNs5208.aux_eq_lem_8230 G (G.aux_sym_8828 (fstHom k k k) hy) h_step_51736
  refine ⟨fun a => (y a).snd, AuxNs5208.aux_lem_19846 G hy (funext fun a => ?_)⟩
  have := congrFun hfst a
  ext <;> simp_all

private theorem alg_hom_sum_lem_3 (hT : ∀ j, T.AuxStruct170 j) (hV : D.AuxNs5088 ρ') (hC : D.AuxNs200 ρ')
    {o : Fin (cardDef_61 r t + 1)} {e : Fin (cardDef_61 r t + 1) → k}
    (h0 : (D.group hT hV hC).aux_sym_6738 (0 : E.aux_sym_3628 k) o e) {κ : Fin t → Fin (cardDef_61 r t + 1) → k}
    (hκ : ∀ j, (D.group hT hV hC).aux_sym_6738 (E.aux_sym_2624 (.ofMul (Pi.mulSingle j (auxDef_5942 (1 : k))))) o
      fun a => inl (e a) + inr (κ j a))
    {R : Type} [CommRing R] [Algebra k R] (w : Fin t → R) :
    (D.group hT hV hC).aux_sym_6738 (E.aux_sym_2624 (.ofMul fun i => auxDef_5942 (w i))) o
      fun a => inl (algebraMap k R (e a)) + inr (∑ j, algebraMap k R (κ j a) * w j) := by
  set G := D.group hT hV hC
  have ht := AuxNs5208.aux_lem_7565 G h0
  have key : ∀ s : Finset (Fin t), G.aux_sym_6738 (E.aux_sym_2624 (.ofMul fun i => if i ∈ s then auxDef_5942 (w i) else 1)) o
      fun a => inl (algebraMap k R (e a)) + inr (∑ j ∈ s, algebraMap k R (κ j a) * w j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, if_false, Finset.sum_empty]
      rw [show (Additive.ofMul fun _ : Fin t => (1 : (DualNumber R)ˣ)) = 0 from ofMul_one, map_zero]
      exact AuxNs5208.aux_lem_19846 G (AuxNs5208.alg_hom_lem_40 G h0 _) (funext fun a => by ext <;> simp [algebraMap_eq_inl'])
    | insert j s hj ih =>
      have hsplit : (fun i => if i ∈ insert j s then auxDef_5942 (w i) else 1) =
          (fun i => if i ∈ s then auxDef_5942 (w i) else 1) *
            fun i => Units.map (algHomDef_48 (k := k) R (w j) : DualNumber k →* DualNumber R) ((Pi.mulSingle j (auxDef_5942 (1 : k)) : Fin t → (DualNumber k)ˣ) i) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [hj, aux_eq_lem_14603]
        · simp [hij, Pi.mulSingle_apply]
      rw [hsplit, ofMul_mul, map_add, ← E.alg_hom_fld_16]
      have h2 := AuxNs5208.aux_lem_19846 G (G.aux_sym_8828 (algHomDef_48 (k := k) R (w j)) (hκ j))
        (funext fun a => by simp [alg_hom_eq_lem_406] :
          (fun a => algHomDef_48  (k := k) R (w j) (inl (e a) + inr (κ j a))) =
            fun a => inl (algebraMap k R (e a)) + inr (algebraMap k R (κ j a) * w j))
      exact AuxNs5208.aux_lem_19846 G (ht R _ _ _ _ ih h2) (funext fun a => by rw [Finset.sum_insert hj, add_comm (algebraMap k R (κ j a) * w j)])
  have := key Finset.univ
  simp only [Finset.mem_univ, if_true] at this
  exact this

theorem aux_lem_31044 (hT : ∀ j, T.AuxStruct170 j) (hV : D.AuxNs5088 ρ') (hC : D.AuxNs200 ρ') {o : Fin (cardDef_61 r t + 1)}
    {e : Fin (cardDef_61 r t + 1) → k} (h0 : (D.group hT hV hC).aux_sym_6738 (0 : E.aux_sym_3628 k) o e)
    {c : Fin (cardDef_61 r t + 1) → Fin (cardDef_61 r t + 1) → Fin (cardDef_61 r t + 1) →
      MvPolynomial (Fin (cardDef_61 r t + 1)) k}
    (h_step_13865 : (D.group hT hV hC).mvpolyAlgHomAevalDef_20 o e c) (a : Fin (cardDef_61 r t + 1)) (l : Fin (r + 1)) :
    ∃ (P : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (κ : Fin t → k),
      ∀ (R : Type) [CommRing R] [Algebra k R] (ξ aux_sym_444 : Fin (r + 1) → R) (U : Fin t → (DualNumber R)ˣ),
        ξ l = 1 → aux_sym_444 l = 0 → (∀ i, aeval (fun m => inl (ξ m) + inr (aux_sym_444 m) : Fin (r + 1) → DualNumber R) (ρ i) = 0) →
        ∑ m, aeval (fun m => (D.aux_sym_313 l (fun m => inl (ξ m) + inr (aux_sym_444 m)) U m).fst)
            (c a ((index r t).symm (l, l, none)) m) * (D.aux_sym_313 l (fun m => inl (ξ m) + inr (aux_sym_444 m)) U m).snd =
          ∑ m, aeval ξ (P m) * aux_sym_444 m +
            ∑ j, algebraMap k R (κ j) * ((U j : DualNumber R).snd * (((U j)⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst) := by
  choose κ hκ using fun j => aux_exists_lem_50 D hT hV hC h0 j
  set G := D.group hT hV hC
  set c0 := (index r t).symm (l, l, none)
  set Y : Fin (cardDef_61 r t + 1) → MvPolynomial (Fin (r + 1)) k :=
    fun m => X (index r t m).2.1 * D.H l (index r t m).1 (index r t m).2.2 with hY
  refine ⟨fun n => ∑ m, bind₁ Y (c a c0 m) * pderiv n (Y m), fun j => κ j a, ?_⟩
  intro R _ _ ξ aux_sym_444 U hl hl' hρ
  set aux_sym_9684 : Fin (r + 1) → DualNumber R := fun m => inl (ξ m) + inr (aux_sym_444 m) with h_step_31383
  have hxd : aux_sym_9684 l = 1 ∧ ∀ i, aeval aux_sym_9684 (ρ i) = 0 := ⟨by simp [aux_sym_9684, hl, hl'], hρ⟩
  let π : DualNumber R →ₐ[k] DualNumber R := (inlAlgHom k R R).comp (fstHom k R R)
  have hπ : ∀ v, π v = inl v.fst := fun v => rfl
  have h_step_27897 : ∀ u : Fin t → (DualNumber R)ˣ, G.aux_sym_6738 (D.sec l _ ⟨aux_sym_9684, hxd⟩ + E.aux_sym_2624 (.ofMul u) -
      E.map π (D.sec l _ ⟨aux_sym_9684, hxd⟩ + E.aux_sym_2624 (.ofMul u))) o fun a => inl (algebraMap k R (e a)) +
        inr (∑ m, aeval (fun m => (D.aux_sym_313 l aux_sym_9684 u m).fst) (c a c0 m) * (D.aux_sym_313 l aux_sym_9684 u m).snd) := by
    intro u
    have hP := of_aeval_lem D l ⟨aux_sym_9684, hxd⟩ u
    refine h_step_13865 R c0 _ _ _ _ (AuxNs5208.aux_lem_19846 G hP (funext fun m => (inl_fst_add_inr_snd_eq _).symm)) ?_
    exact AuxNs5208.aux_lem_19846 G (G.aux_sym_8828 π hP) (funext fun m => hπ _)
  have h1 := h_step_27897 U
  have hS := h_step_27897 1
  rw [ofMul_one, map_zero, add_zero] at hS
  have hB : G.aux_sym_6738 (E.aux_sym_2624 (.ofMul U) - E.map π (E.aux_sym_2624 (.ofMul U))) o fun a => inl (algebraMap k R (e a)) +
      inr (∑ j, algebraMap k R (κ j a) *
        ((U j : DualNumber R).snd * (((U j)⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst)) := by
    have hU : E.aux_sym_2624 (.ofMul U) - E.map π (E.aux_sym_2624 (.ofMul U)) = E.aux_sym_2624 (.ofMul fun i =>
        auxDef_5942 ((U i : DualNumber R).snd * (((U i)⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst)) := by
      rw [E.alg_hom_fld_16, ← map_sub, ← ofMul_div]
      congr 1
      congr 1
      funext i
      rw [Pi.div_apply]
      exact alg_hom_lem_65 (U i)
    rw [hU]
    exact alg_hom_sum_lem_3 D hT hV hC h0 hκ _
  have hsum := AuxNs5208.aux_lem_7565 G h0 R _ _ _ _ hS hB
  have heq : D.sec l _ ⟨aux_sym_9684, hxd⟩ + E.aux_sym_2624 (.ofMul U) - E.map π (D.sec l _ ⟨aux_sym_9684, hxd⟩ + E.aux_sym_2624 (.ofMul U)) =
      (D.sec l _ ⟨aux_sym_9684, hxd⟩ - E.map π (D.sec l _ ⟨aux_sym_9684, hxd⟩)) +
        (E.aux_sym_2624 (.ofMul U) - E.map π (E.aux_sym_2624 (.ofMul U))) := by
    rw [map_add]; abel
  have h2 := congrArg TrivSqZeroExt.snd
    (congrFun (AuxNs5208.aux_eq_lem_8230 G h1 ((congrArg (fun P => G.aux_sym_6738 P o _) heq).mpr hsum)) a)
  simp only [snd_add, snd_inl, snd_inr, zero_add] at h2
  rw [h2]
  congr 1
  have hc : ∀ m, D.aux_sym_313 l aux_sym_9684 1 m = inl (aeval ξ (Y m)) + inr (∑ n, aeval ξ (pderiv n (Y m)) * aux_sym_444 n) :=
    fun m => by rw [aeval_eq_lem_151, aeval_of_mvpoly_lem_38]
  have hb : ∀ p, aeval (fun m => aeval ξ (Y m)) p = aeval ξ (bind₁ Y p) := fun p => (aeval_bind₁ _ _ _).symm
  simp only [hc, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add, hb]
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end AuxNs260
end AuxNs3328
end AuxNs3019.AuxNs3294
