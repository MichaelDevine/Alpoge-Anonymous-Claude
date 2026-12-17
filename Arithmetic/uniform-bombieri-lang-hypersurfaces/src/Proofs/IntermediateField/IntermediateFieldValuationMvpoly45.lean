import Proofs.Galois.GaloisNumberFieldPlace2
import Proofs.Galois.GaloisIntermediateFieldNumberField23
import Proofs.MvPolynomial.MvpolyAlgHomOption2
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHomMem3
import Proofs.General.AuxLtLemmas11

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone
open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938


section
variable {n : ℕ}

private theorem aux_lem_10441 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hB, hz⟩ := hx
  exact ⟨H, hH, ⟨hB.1.trans h, hB.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem aux_lem_9288 {g g' : ℕ} {K : Type} [Field K] [CharZero K] {z : Fin n → K} (h : g ≤ g')
    (hz : AuxNs4866 g z) : AuxNs4866 g' z := by
  obtain ⟨hi, hn, k, hk, w, hw, hgen⟩ := hz
  exact ⟨hi, hn.trans h, k, hk.trans h, w, fun l => aux_lem_10441 h (hw l), hgen⟩

private theorem aux_lem_8650 {X : aux_sym_6047 n} {r g g' : ℕ} {e : Fin r → X.K} (h : g ≤ g') (he : X.AuxStruct302 g e) :
    X.AuxStruct302 g' e := ⟨he.1.trans h, fun i => aux_lem_10441 h (he.2 i)⟩

private theorem aeval_eq_of_mvpoly_ring_hom_lem_23 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (v : σ → A)
    (P : MvPolynomial σ ℤ) : f (aeval v P) = aeval (f ∘ v) P := by
  simp only [aeval_def, MvPolynomial.eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private theorem eq_of_intermediate_field_ring_hom_lem_3 {A C : Type} [Field A] [Field C] [CharZero C] (f : A →+* C)
    {K : IntermediateField ℚ C} (h : Set.range f = (K : Set C)) {y : C} (hy : y ∈ K) : ∃ b, f b = y := by
  have : y ∈ Set.range f := by rw [h]; exact hy
  exact this

private theorem aux_le_lem_4312 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b := by
  have h := hG.2 b
  have : b < (b + 2) ^ (b + 2) := lt_of_lt_of_le (by omega : b < b + 2) (Nat.le_self_pow (by omega) _)
  omega

private theorem aux_sym_582 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k generalizing b with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact (aux_le_lem_4312 hG b).trans (ih (G b))

private theorem aux_le_lem_5421 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j b : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact aux_sym_582 hG d _

end


theorem aux_lem_15038 : auxDef_3601 := by
  intro h_step_23605 h_step_18817 h_step_16704 G G' h_step_51950 h_step_15592 hSub h_step_21497 h_step_11312 s n Q X x h_step_4500 h_step_5138 h_step_41950
  have hG := h_step_51950.1
  obtain ⟨hQs, h_step_52670, h_step_16026, h_step_47733⟩ := id h_step_41950
  obtain ⟨h_step_26073, -, -, ⟨p₀, hp₀, hx₀⟩, hτ⟩ := id h_step_16026
  have hxF : X.AuxStruct302 s x := (h_step_47733 _ (h_step_4500.point X.K x h_step_26073).1).1
  have h_step_30850 : 0 < Q.W := h_step_4500.weights.1
  have hWs : Q.W ≤ s := by have := hQs.1; omega
  have h_step_38299 : Q.N + 1 ≤ s := by have := hQs.1; omega
  have hns : n ≤ s := h_step_52670.2.1
  obtain ⟨i, F, hi, hF0, h_step_42471, h_step_26230⟩ := h_step_16704 Q n s (s * ((n + 5) * Q.E + 1)) X x h_step_4500 h_step_5138 h_step_16026
  obtain ⟨aux_sym_7333, he0, h_step_14710, h_step_39673, h_step_49797, hsum⟩ := AuxNs3185.aux_le_lem_2007 hG (i := i) hQs hns hi h_step_30850
  set M := (s * ((n + 5) * Q.E + 1) * Q.aux_sym_217 s + (n + 5) * Q.E + 1) * Q.W with hM
  set e := (s * ((n + 5) * Q.E + 1) * Q.aux_sym_217 s + i) * Q.W with he
  set s₁ := G^[10] s with hs₁
  have h_step_22058 : ∀ k ≤ 10, G^[k] s ≤ s₁ := fun k hk => aux_le_lem_5421 hG hk
  have h_step_10907 : Q.pow x p₀ = 1 := by simp [System.pow, hp₀, hx₀]
  let K₀ : IntermediateField ℚ X.K := ⨅ a : {a : X.K // a ≠ 0}, gen (Q.aux_sym_226 (a : X.K)⁻¹ x)
  have h_step_54875 : ∀ y, (∀ a : X.K, a ≠ 0 → y ∈ gen (Q.aux_sym_226 a⁻¹ x)) → y ∈ K₀ := fun y hy => by
    show y ∈ (K₀ : Set X.K)
    rw [IntermediateField.coe_iInf]
    exact Set.mem_iInter.2 fun a => hy a a.2
  have h_step_45791 : ∀ y ∈ K₀, ∀ a : X.K, a ≠ 0 → y ∈ gen (Q.aux_sym_226 a⁻¹ x) := fun y hy a ha => by
    have : y ∈ (K₀ : Set X.K) := hy
    rw [IntermediateField.coe_iInf] at this
    exact Set.mem_iInter.1 this ⟨a, ha⟩
  have h_step_6061 : ∀ a : X.K, a ≠ 0 → ∀ p k, Q.pow x p * a ^ (k * Q.W) ∈ gen (Q.aux_sym_226 a⁻¹ x) :=
    fun a ha p k => IntermediateFieldMvpolyNs24.aux_mem_lem_2152 h_step_18817 h_step_4500 h_step_26073 hp₀ hx₀ ha p k
  have h_step_28525 : ∀ p, Q.pow x p ∈ K₀ := fun p => h_step_54875 _ fun a ha => by
    simpa using h_step_6061 a ha p 0
  have h_step_38986 : ∀ l, X.τ l ∈ K₀ := fun l => by
    obtain ⟨p, hp⟩ := hτ l; rw [← hp]; exact h_step_28525 p
  obtain ⟨B, ιB, h_step_10698, h_step_46061⟩ := (h_step_23605 n X).2 K₀ h_step_38986
  choose aux_sym_2552 h_step_17361 using fun p => eq_of_intermediate_field_ring_hom_lem_3 ιB h_step_46061 (h_step_28525 p)
  obtain ⟨aux_sym_10213, h_step_43326⟩ := eq_of_intermediate_field_ring_hom_lem_3 ιB h_step_46061 (h_step_54875 F fun a ha => h_step_42471 a ha)
  have h_step_39657 : ∀ g b, aux_sym_9536 g B.τ b ↔ aux_sym_9536 g X.τ (ιB b) := fun g b =>
    (((h_step_23605 n X).1 B ιB h_step_10698).2.2.1 g b).symm
  have h_step_23063 : ∀ p, aux_sym_9536 (G s) X.τ (Q.pow x p) := MvpolyAlgHomNs7.aux_lem_31385 h_step_15592 hWs hxF.2
  have haS : ∀ a, aux_sym_9536 s X.τ a → ∀ p, aux_sym_9536 s₁ X.τ (Q.pow x p * a ^ e) := fun a ha p =>
    aux_lem_10441 h_step_49797 (MvpolyAlgHomNs7.aux_lem_9030 h_step_15592 hWs hxF.2 ha p e)
  let aux_sym_9638 : Set (AuxStruct121 B) := {C | AuxNs4866 s₁ C.Y.τ ∧ C.Y.AuxStruct302 s₁ C.t ∧ aux_sym_9536 s₁ C.Y.τ C.a ∧ C.a ≠ 0 ∧
    ∀ i, C.Y.AuxNs4408 C.t M (C.a * C.ι (aux_sym_2552 i * aux_sym_10213))}
  let h_step_20510 : Set (AuxStruct121 B) := {C | C ∈ aux_sym_9638 ∧ ∀ i, C.Y.auxDef_6705 C.t M (C.a * C.ι (aux_sym_2552 i * aux_sym_10213))}
  have h_step_21632 : ∀ p a (r : ℕ) (t : Fin r → X.K), Q.pow x p ≠ 0 → a ≠ 0 → aux_sym_9536 s X.τ a →
      X.AuxStruct302 (G s) t → (∀ O, AuxNs711 O t → Q.AuxNs1162 x O a) →
      (⟨X, ιB, h_step_10698, r, t, Q.pow x p * a ^ e⟩ : AuxStruct121 B) ∈ aux_sym_9638 := by
    intro p a r t hp ha aux_sym_10975 ht h_step_50365
    refine ⟨aux_lem_9288 (h_step_22058 0 (by norm_num)) h_step_52670, aux_lem_8650 (h_step_22058 1 (by norm_num)) ht, haS a aux_sym_10975 p,
      mul_ne_zero hp (pow_ne_zero _ ha), fun i' O hO hc => ?_⟩
    obtain ⟨u, hu⟩ := (h_step_26230 p i').1 O a ha hO (h_step_50365 O hc)
    refine ⟨u, ?_⟩
    have : Q.pow x p * a ^ e * ιB (aux_sym_2552 i' * aux_sym_10213) =
        Q.pow x p * Q.pow x i' * a ^ ((s * ((n + 5) * Q.E + 1) * Q.aux_sym_217 s + i) * Q.W) * F := by
      rw [map_mul, h_step_17361, h_step_43326]; ring
    show X.Le O M _ u
    rw [this]; exact hu

  have h_step_27375 : ∀ p a (z : Fin Q.r × (Fin Q.N → X.K)) l, Q.pow x p ≠ 0 → a ≠ 0 → aux_sym_9536 s X.τ a →
      z ∈ Q.aux_sym_4531 x → aeval (Q.aux_sym_226 a⁻¹ z.2) (Q.δ z.1 l) ≠ 0 →
      ∃ (Y : aux_sym_6047 n) (ι : Y.K →+* X.K) (x' z' : Fin Q.N → Y.K) (κ : B.K →+* Y.K) (hκ : κ ∘ B.τ = Y.τ) (aux_sym_10625 : Y.K),
        Q.ringHomAevalDef_2 ι x a z l x' z' ∧ gen (Fin.append x' z') = ⊤ ∧ (∀ b, ι (κ b) = ιB b) ∧
        ι aux_sym_10625 = Q.pow x p * a ^ e ∧
        (⟨Y, κ, hκ, Q.N + 1, Fin.cons (aeval z' (Q.δ z.1 l))⁻¹ z', aux_sym_10625⟩ : AuxStruct121 B) ∈ h_step_20510 := by
    intro p a z l hp ha aux_sym_10975 hz hδ
    have hsub : ∀ y ∈ gen (Q.aux_sym_226 a⁻¹ x), y ∈ gen (Fin.append (Q.aux_sym_226 a⁻¹ x) (Q.aux_sym_226 a⁻¹ z.2)) := by
      intro y hy
      refine IntermediateField.adjoin.mono _ _ _ ?_ hy
      rintro _ ⟨q, rfl⟩
      exact ⟨Fin.castAdd _ q, Fin.append_left _ _ q⟩
    have hτ₁ : ∀ l, X.τ l ∈ gen (Fin.append (Q.aux_sym_226 a⁻¹ x) (Q.aux_sym_226 a⁻¹ z.2)) := fun l =>
      hsub _ (h_step_45791 _ (h_step_38986 l) a ha)
    obtain ⟨Y, ι, h_step_34694, h_step_52911⟩ := (h_step_23605 n X).2 _ hτ₁
    have h_step_18399 : ∀ q, ∃ b, ι b = Q.aux_sym_226 a⁻¹ x q := fun q => eq_of_intermediate_field_ring_hom_lem_3 ι h_step_52911
      (IntermediateField.subset_adjoin _ _ ⟨Fin.castAdd _ q, Fin.append_left _ _ q⟩)
    have h_step_14531 : ∀ q, ∃ b, ι b = Q.aux_sym_226 a⁻¹ z.2 q := fun q => eq_of_intermediate_field_ring_hom_lem_3 ι h_step_52911
      (IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd _ q, Fin.append_right _ _ q⟩)
    choose x' hx' using h_step_18399
    choose z' hz' using h_step_14531
    obtain ⟨aux_sym_10625, h_step_53827⟩ := eq_of_intermediate_field_ring_hom_lem_3 ι h_step_52911 (hsub _ (h_step_6061 a ha p (s * ((n + 5) * Q.E + 1) * Q.aux_sym_217 s + i)))
    obtain ⟨κ, h_step_13970⟩ := IntermediateFieldMvpolyNs24.ring_hom_eq_lem_89 ιB ι (by
      rintro _ ⟨b, rfl⟩
      have : ιB b ∈ K₀ := by
        have : ιB b ∈ Set.range ιB := ⟨b, rfl⟩
        rw [h_step_46061] at this; exact this
      rw [h_step_52911]; exact hsub _ (h_step_45791 _ this a ha))
    have hκ : κ ∘ B.τ = Y.τ := funext fun l => ι.injective (by
      rw [Function.comp_apply, h_step_13970]
      exact (congrFun h_step_10698 l).trans (congrFun h_step_34694 l).symm)
    have h_step_8010 : ι ∘ x' = Q.aux_sym_226 a⁻¹ x := funext hx'
    have h_step_13347 : ι ∘ z' = Q.aux_sym_226 a⁻¹ z.2 := funext hz'
    have aux_sym_5513 : ι (aeval z' (Q.δ z.1 l)) = aeval (Q.aux_sym_226 a⁻¹ z.2) (Q.δ z.1 l) := by
      rw [aeval_eq_of_mvpoly_ring_hom_lem_23, h_step_13347]
    have h_step_52168 : Q.ringHomAevalDef_2 ι x a z l x' z' := ⟨h_step_34694, ha, hz, h_step_8010, h_step_13347, fun h => hδ (by rw [← aux_sym_5513, h, map_zero])⟩
    have hTY : ∀ g b, aux_sym_9536 g Y.τ b ↔ aux_sym_9536 g X.τ (ι b) := fun g b =>
      (((h_step_23605 n X).1 Y ι h_step_34694).2.2.1 g b).symm
    obtain ⟨h_step_3067, h_step_21803⟩ := MvpolyAlgHomNs7.aeval_lem_28 hG h_step_15592 h_step_4500 hQs (h_step_47733 z hz).1.2 aux_sym_10975
    have hreg : ∀ i', Y.auxDef_6705 (Fin.cons (aeval z' (Q.δ z.1 l))⁻¹ z') M (aux_sym_10625 * κ (aux_sym_2552 i' * aux_sym_10213)) := by
      intro i'
      refine (h_step_26230 p i').2 Y ι a z l x' z' _ h_step_52168 ?_
      rw [map_mul, h_step_53827, h_step_13970, map_mul, h_step_17361, h_step_43326, he]
      ring
    refine ⟨Y, ι, x', z', κ, hκ, aux_sym_10625, h_step_52168, IntermediateFieldMvpolyNs24.eq_of_ring_hom_lem_177 ι _ _ x' z' h_step_52911 h_step_8010 h_step_13347, h_step_13970, h_step_53827, ⟨?_, ?_, ?_, ?_, ?_⟩, hreg⟩
    · exact aux_lem_9288 (h_step_22058 1 (by norm_num)) (hSub s n Y X ι h_step_34694 h_step_52670)
    · refine ⟨h_step_38299.trans (h_step_22058 0 (by norm_num)), fun q => ?_⟩
      dsimp only
      refine Fin.cases ?_ (fun q => ?_) q
      · rw [Fin.cons_zero, hTY, map_inv₀, aux_sym_5513]
        exact aux_lem_10441 (h_step_22058 4 (by norm_num)) (h_step_21803 _ _)
      · rw [Fin.cons_succ, hTY, hz' q]
        exact aux_lem_10441 (h_step_22058 4 (by norm_num)) (h_step_3067 q)
    · rw [hTY, h_step_53827]; exact haS a aux_sym_10975 p
    · intro h
      exact mul_ne_zero hp (pow_ne_zero e ha) (by rw [← h_step_53827]; exact (congrArg ι (show aux_sym_10625 = 0 from h)).trans (map_zero ι))
    · intro i' O hO hc
      obtain ⟨u, -, hu⟩ := hreg i' O hO hc
      exact ⟨u, hu⟩

  have aux_sym_3753 : aux_sym_9536 s X.τ 1 := hx₀ ▸ hxF.2 p₀
  obtain ⟨l₀, hl₀⟩ := h_step_26073.2
  have h_step_2894 : Q.aux_sym_226 (1 : X.K)⁻¹ x = x := funext fun q => by simp [System.aux_sym_226]
  have aux_sym_8036 : h_step_20510.Nonempty := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hC⟩ := h_step_27375 p₀ 1 (Q.base, x) l₀ (by rw [h_step_10907]; exact one_ne_zero)
      one_ne_zero aux_sym_3753 (h_step_4500.point X.K x h_step_26073).1 (by rw [h_step_2894]; exact hl₀)
    exact ⟨_, hC⟩
  let P : AuxNs425 n :=
    { B := B, N := Q.N, y := aux_sym_2552, m := M, log := aux_sym_9638, reg := h_step_20510
      one := ⟨p₀, ιB.injective (by rw [h_step_17361, h_step_10907, map_one])⟩
      basis := fun l => by
        obtain ⟨p, hp⟩ := hτ l
        exact ⟨p, ιB.injective (by rw [h_step_17361, hp]; exact (congrFun h_step_10698 l).symm)⟩
      sub := fun C hC => hC.1
      nonempty := aux_sym_8036
      ne := fun C hC => hC.2.2.2.1
      cover := fun O hO => by
        obtain ⟨O', h_step_27837⟩ := ((h_step_23605 n X).1 B ιB h_step_10698).2.2.2 O
        obtain ⟨a, r, c, ha0, aux_sym_10975, -, h_step_23357, aux_sym_6589, h_step_50365, -⟩ :=
          h_step_21497 s n Q X x O'.ValueGroup (fun y => O'.valuation y) h_step_4500 h_step_41950
        refine ⟨_, h_step_21632 p₀ a r _ (by rw [h_step_10907]; exact one_ne_zero) ha0 aux_sym_10975 h_step_23357 h_step_50365, O', ⟨fun q => ?_, fun k => ?_⟩, h_step_27837⟩
        · have : ((q : B.K)) ∈ O.comap (RingHom.id _) := hO q
          rw [← h_step_27837] at this
          simpa using this
        · show a / c k ∈ O'
          rw [← O'.valuation_le_one_iff, map_div₀]
          have hc : O'.valuation (c k) ≠ 0 := (Valuation.ne_zero_iff _).2 (aux_sym_6589 k).1
          exact (div_le_one₀ (zero_lt_iff.2 hc)).2 (aux_sym_6589 k).2 }
  have h_step_87 : P.AuxNs32 s₁ := ⟨aux_lem_9288 (h_step_22058 1 (by norm_num)) (hSub s n B X ιB h_step_10698 h_step_52670),
    ⟨(Nat.le_succ _).trans (h_step_38299.trans (h_step_22058 0 (by norm_num))),
      fun p => (h_step_39657 _ _).2 (by rw [h_step_17361]; exact aux_lem_10441 (h_step_22058 1 (by norm_num)) (h_step_23063 p))⟩,
    h_step_39673, fun C hC => ⟨hC.1, hC.2.1, hC.2.2.1⟩⟩
  have h_step_16914 : aux_sym_10213 ≠ 0 := fun h => hF0 (by rw [← h_step_43326, h, map_zero])
  have h_step_39005 : ∀ k, P.AuxNs6072 1 (P.y k * aux_sym_10213) := fun k =>
    ⟨fun C hC => by simpa only [mul_one, pow_one] using hC.2.2.2.2 k,
      fun C hC => by simpa only [mul_one, pow_one] using hC.2 k⟩
  obtain ⟨L, F', h_step_14704, h_step_36174, h_step_11022, h_step_35812, h_step_49205⟩ := h_step_11312 s₁ n P aux_sym_10213 h_step_87 h_step_16914 h_step_39005
  have aux_sym_7102 : L ≤ G^[11] s := by
    have : G^[11] s = G s₁ := by rw [hs₁, ← Function.iterate_succ_apply' G 10 s]
    rw [this]; exact h_step_36174
  refine ⟨M * L, e * L, L, ιB F', Nat.mul_pos aux_sym_7333 h_step_14704, Nat.mul_pos he0 h_step_14704, h_step_14704, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hsum L aux_sym_7102).trans ((aux_le_lem_5421 hG (by norm_num : 14 ≤ 99)).trans (h_step_51950.2 s))
  · calc s * (M * L) = s * M * L := by ring
      _ ≤ (s + 1) * e * L := Nat.mul_le_mul_right _ h_step_14710
      _ = (s + 1) * (e * L) := by ring
  · exact fun h => h_step_11022 (ιB.injective (by rw [h, map_zero]))
  · refine aux_lem_10441 ?_ ((h_step_39657 _ _).1 h_step_35812)
    have : G s₁ = G^[11] s := by rw [hs₁, ← Function.iterate_succ_apply' G 10 s]
    rw [this]; exact (aux_le_lem_5421 hG (by norm_num : 11 ≤ 99)).trans (h_step_51950.2 s)
  · intro p a ha hp aux_sym_10975
    refine ⟨fun r t ht h_step_50365 => ?_, fun z hz l hδ => ?_⟩
    · have hC := h_step_21632 p a r t hp ha aux_sym_10975 (aux_lem_8650 (aux_le_lem_4312 hG s) ht) h_step_50365
      have h := h_step_49205.1 _ hC
      have : (Q.pow x p * a ^ e) ^ L * ιB F' = Q.pow x p ^ L * a ^ (e * L) * ιB F' := by ring
      rw [← this]; exact h
    · obtain ⟨Y, ι, x', z', κ, hκ, aux_sym_10625, h_step_52168, hgen, h_step_13970, h_step_53827, hC⟩ := h_step_27375 p a z l hp ha aux_sym_10975 hz hδ
      refine ⟨Y, ι, x', z', aux_sym_10625 ^ L * κ F', h_step_52168, hgen, ?_, h_step_49205.2 _ hC⟩
      rw [map_mul, map_pow, h_step_53827, h_step_13970]; ring

end aux_sym_5167.aux_sym_7962.Cone
