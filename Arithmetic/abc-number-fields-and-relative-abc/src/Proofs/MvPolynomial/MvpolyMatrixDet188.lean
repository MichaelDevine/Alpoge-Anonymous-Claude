import Proofs.MvPolynomial.MvpolyMatrixDet182

noncomputable section
namespace aux_sym_5167.AuxNs108.AuxNs400
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.One
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open Fintype (card)
open AuxNs3376 (aeval_eq_of_mvpoly_lem_60 mvpoly_aeval_eq_lem_48 aux_sym_3880 mvpoly_lem_83
  mvpoly_lem_307 aux_sym_10023)
open aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207
variable {F : Type} [Field F]

namespace AuxNs4448

theorem aux_sym_413 (hB : AuxNs3435) {τ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial τ ℤ) := by
  simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem mvpoly_lem_226 (hB : AuxNs3435) {τ : Type} (i : τ) : aux_sym_388 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ Empty 1 1 0 0).2.2.1 i

theorem det_of_mvpoly_matrix_lem_9 (hB : AuxNs3435) {τ ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ}
    (M : Matrix ι ι (MvPolynomial τ ℤ)) (h : ∀ i j, aux_sym_388 g (M i j)) :
        aux_sym_388 (card ι * (g + card ι)) M.det :=
  (hB τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem aux_le_lem_7411 (N g W D l' : ℕ) :
    auxDef_621 N g + g + 1 ≤ auxDef_1545 N g W D l' ∧ ∀ n ≤ N, n * (2 * g + n) ≤
        auxDef_1545 N g W D l' := by
  have h1 : auxDef_621 N g + g + 1 ≤ auxDef_1545 N g W D l' := by
    unfold auxDef_1545
    have := Nat.le_mul_of_pos_left (auxDef_621 N g + g + 2)
      (by positivity : 0 < 100 * (auxDef_14122 N W D l' + auxDef_621 N g + 3) * (N + 1) ^ 2)
    omega
  refine ⟨h1, fun n hn => ?_⟩
  have h2 : n * (2 * g + n) ≤ auxDef_621 N g := by
    unfold auxDef_621
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

theorem aeval_lem_77 (hB : AuxNs3435) {τ : Type} {g : ℕ} (w : τ → F) {P : MvPolynomial τ ℤ}
    (hP : aux_sym_388 g P) : AuxNs6360 g w (aeval w P) :=
  ⟨P, 1, hP, aux_sym_413 hB g, by simp, by simp⟩

theorem aux_lem_31054 (hB : AuxNs3435) {τ τ' : Type} {g : ℕ} (w : τ' → F) (f : τ → τ') {y : F}
    (hy : AuxNs6360 g (w ∘ f) y) : AuxNs6360 g w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨rename f a, rename f b, aux_sym_10023 hB ha f,
      aux_sym_10023 hB hb f, by rwa [aeval_rename],
    by rw [aeval_rename, aeval_rename, hab]⟩

theorem aux_lem_26012 (hB : AuxNs3435) {τ : Type} {g : ℕ} {w : τ → F} {y : F}
    (hy : AuxNs6360 g w y) (i : τ)
    (hi : w i ≠ 0) : AuxNs6360 (g + 1) w (y / w i) := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  refine ⟨a, b * X i, (hB τ τ g (g + 1) a a).1 (by omega) ha,
    (hB τ τ g 1 b (X i)).2.2.2.2.2.2.1 hb ((hB τ τ 1 1 b b).2.2.1 i), ?_, ?_⟩
  · simp [h0, hi]
  · rw [map_mul, aeval_X, ← hab]
    field_simp

variable {σ γ' : Type} [Fintype σ] [DecidableEq σ] {s r r' g : ℕ} (𝓛 : AuxNs455 σ r) {c₀ : 𝓛.γ → F}
  (ε : Fin s ≃ σ) (c' : γ' → F)
  (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F)
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F)

theorem card_lem_33 (hB : AuxNs3435) (hT : AuxNs2603) (hS : 𝓛.AuxNs32 g)
    (h_step_31185 : aux_sym_6738 𝓛 c₀ x V A)
    (hν : ∀ b l, AuxNs6360 g (Sum.elim c' x) (ν b l)) (k : auxDef_35 (σ ⊕ Fin r) s 𝓛.s r') :
    AuxNs6360 (auxDef_621 (card σ + r) g + g + 1) (Sum.elim (Sum.elim c₀ c') x)
      (aux_sym_2944 (aux_sym_5042 ε x V A ν) k) := by
  have hc : Sum.elim c₀ x = Sum.elim (Sum.elim c₀ c') x ∘ Sum.map Sum.inl id := by
    funext k; rcases k with k | l <;> rfl
  have hc' : Sum.elim c' x = Sum.elim (Sum.elim c₀ c') x ∘ Sum.map Sum.inr id := by
    funext k; rcases k with k | l <;> rfl
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩
  · refine aux_sym_3880 hB (g := 1) (by omega) ?_
    exact ⟨X (Sum.inr l), 1, (hB _ Empty 1 1 0 0).2.2.1 _,
        aux_sym_413 hB 1, by simp, by simp [aux_sym_2944, aux_sym_5042]⟩
  · have h := (hT σ r g 𝓛 x V A hS h_step_31185 l).1 (ε a)
    rw [hc] at h
    exact aux_sym_3880 hB (by omega) (aux_lem_26012 hB (aux_lem_31054 hB _ _ h) (Sum.inr l)
        (h_step_31185.ne_zero l))
  · have h := (hT σ r g 𝓛 x V A hS h_step_31185 l).2 a
    rw [hc] at h
    exact aux_sym_3880 hB (by omega) (aux_lem_26012 hB (aux_lem_31054 hB _ _ h) (Sum.inr l)
        (h_step_31185.ne_zero l))
  · have h := hν a l
    rw [hc'] at h
    exact aux_sym_3880 hB (by omega) (aux_lem_26012 hB (aux_lem_31054 hB _ _ h) (Sum.inr l)
        (h_step_31185.ne_zero l))

omit [DecidableEq σ] in
theorem card_le_lem_309 (hs : s = card σ) (hs' : 𝓛.s ≤ card σ) (hr' : r' ≤ card σ) :
    card (auxDef_35 (σ ⊕ Fin r) s 𝓛.s r') ≤ 3 * (card σ + r + 1) ^ 2 := by
  simp only [auxDef_35, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h1 := Nat.mul_le_mul_left (card σ + r) hs'
  have h2 := Nat.mul_le_mul_left (card σ + r) hr'
  subst hs
  nlinarith

omit [DecidableEq σ] in
theorem card_le_lem_254 (hr' : r' ≤ card σ) :
    card (aux_sym_264 (σ ⊕ Fin r) r' r) ≤ (card σ + r) * (card σ + r) + 4 * (card σ + r) + 2 := by
  simp only [aux_sym_264, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  have := Nat.mul_le_mul_left (card σ + r + 1) (show r' + r ≤ card σ + r by omega)
  nlinarith

theorem card_of_mvpoly_aeval_lem (hB : AuxNs3435) (hT : AuxNs2603) (hQ : AuxNs2748)
    (hS : 𝓛.AuxNs32 g)
    (h_step_31185 : aux_sym_6738 𝓛 c₀ x V A) (hν : ∀ b l, AuxNs6360 g (Sum.elim c' x) (ν b l)) (hr' : r' ≤ card σ)
    (W D l' b : ℕ)
    {y : F} (P Q : MvPolynomial (auxDef_35 (σ ⊕ Fin r) s 𝓛.s r') ℤ) (hP : aux_sym_388 b P)
    (hQb : aux_sym_388 b Q)
    (hb : b ≤ auxDef_14122 (card σ + r) W D l' + auxDef_621 (card σ + r) g)
    (h_step_49800 : y = aeval (aux_sym_2944 (aux_sym_5042 ε x V A ν)) P / aeval (aux_sym_2944 (aux_sym_5042 ε x V A ν)) Q)
    (hy : y ≠ 0) :
    AuxNs6360 (auxDef_1545 (card σ + r) g W D l') (Sum.elim (Sum.elim c₀ c') x) y := by
  subst h_step_49800
  have h := hQ hB b (auxDef_621 (card σ + r) g + g + 1) _ (auxDef_35 (σ ⊕ Fin r) s 𝓛.s r') F
    (Sum.elim (Sum.elim c₀ c') x) (aux_sym_2944 (aux_sym_5042 ε x V A ν)) (rename Sum.inr P) (rename Sum.inr Q)
    (card_lem_33 𝓛 ε c' x V A ν hB hT hS h_step_31185 hν) (aux_sym_10023 hB hP _)
        (aux_sym_10023 hB hQb _)
    (by rw [aeval_rename, Sum.elim_comp_inr]; intro h0; exact hy (by rw [h0, div_zero]))
  rw [aeval_rename, aeval_rename, Sum.elim_comp_inr] at h
  refine aux_sym_3880 hB ?_ h
  have hcard := card_le_lem_309 𝓛 (by simpa using Fintype.card_congr ε)
    (by simpa using Fintype.card_le_of_embedding 𝓛.e) hr'
  generalize card (auxDef_35 (σ ⊕ Fin r) s 𝓛.s r') = m at hcard
  unfold auxDef_1545
  generalize card σ + r = N at *
  generalize auxDef_14122 N W D l' = C at *
  generalize auxDef_621 N g = t at *
  have hM : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : m * (t + g + 1) + 1 ≤ 4 * (N + 1) ^ 2 * (t + g + 2) := by
    have := Nat.mul_le_mul_right (t + g + 1) hcard
    nlinarith
  have h3 : 2 * (b + 1) ≤ 2 * (C + t + 3) := by omega
  calc 2 * (b + 1) * (m * (t + g + 1) + 1) ≤ 2 * (C + t + 3) * (4 * (N + 1) ^ 2 * (t + g + 2)) :=
        Nat.mul_le_mul h3 h2
    _ = 8 * ((C + t + 3) * (N + 1) ^ 2 * (t + g + 2)) := by ring
    _ ≤ 100 * ((C + t + 3) * (N + 1) ^ 2 * (t + g + 2)) := Nat.mul_le_mul_right _ (by omega)
    _ = 100 * (C + t + 3) * (N + 1) ^ 2 * (t + g + 2) := by ring

theorem card_lem_60 (hB : AuxNs3435) (hT : AuxNs2603) (hQ : AuxNs2748)
    (hN : AuxNs4422)
    (hC : AuxNs4064) (hS : 𝓛.AuxNs32 g) (h_step_31185 : aux_sym_6738 𝓛 c₀ x V A)
    (hν : ∀ b l, AuxNs6360 g (Sum.elim c' x) (ν b l))
    (hr' : r' ≤ card σ) (D W l' : ℕ) (κ : AuxStruct121 σ s 𝓛.s r)
    (hκ : κ.AuxNs315 (aux_sym_5042 ε x V A ν) W) {y : F}
    (hy0 : y ≠ 0) (hy : y = κ.aux_sym_363 (aux_sym_5042 ε x V A ν) ∨
        (∃ i, y = κ.auxDef_116 (aux_sym_5042 ε x V A ν) i) ∨
      y = (κ.aux_sym_5421 (aux_sym_5042 ε x V A ν) D W l').1 / (κ.aux_sym_5421 (aux_sym_5042 ε x V A ν) D W l').2.1 ∨
      ∃ i, y = (κ.aux_sym_201 (aux_sym_5042 ε x V A ν) i).1 / (κ.aux_sym_201 (aux_sym_5042 ε x V A ν) i).2.1) :
    AuxNs6360 (auxDef_1545 (card σ + r) g W D l') (Sum.elim (Sum.elim c₀ c') x) y := by
  set z := aux_sym_5042 ε x V A ν
  set gen := mvpolyDef_43 (σ ⊕ Fin r) s 𝓛.s r'
  have hgen : gen.map (aeval (aux_sym_2944 z) : MvPolynomial _ ℤ →ₐ[ℤ] F).toRingHom = z := by
    simp only [gen, AuxNs4590.map, mvpolyDef_43, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    rfl
  obtain ⟨h1, h2, h3, h4⟩ := hN σ s 𝓛.s r r' D W l' κ _ F (aeval (aux_sym_2944 z)).toRingHom gen
  rw [hgen] at h1 h2 h3 h4
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩ :=
    hC hB σ s 𝓛.s r r' D W l' κ (by simpa using Fintype.card_le_of_embedding 𝓛.e) hκ.1
  have key := fun {y : F} P Q hP hQb => card_of_mvpoly_aeval_lem 𝓛 ε c' x V A ν hB hT hQ hS h_step_31185 hν hr' W D
      l' _ (y := y)
    P Q hP hQb (Nat.le_add_right _ _)
  rcases hy with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
  · exact key _ 1 aux_sym_6691 (aux_sym_413 hB _) (by rw [map_one, div_one]; exact h2) hy0
  · exact key _ 1 (aux_sym_8407 i) (aux_sym_413 hB _) (by rw [map_one, div_one]; exact h1 i) hy0
  · exact key _ _ aux_sym_9087 aux_sym_7089 (by rw [h4]; rfl) hy0
  · exact key _ _ (aux_sym_5404 i).1 (aux_sym_5404 i).2 (by rw [h3 i]; rfl) hy0

end AuxNs4448

open AuxNs4448 in
theorem aux_lem_6509 : AuxNs4448 := by
  intro hT hQ hN hC hL hB σ γ' _ _ _ s r r' g D W l' 𝓛 F _ c₀
    ε c' x V A ν span hS h_step_31185 hr' hν P
  have hs : s = card σ := by simpa using Fintype.card_congr ε
  have hs' : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  obtain ⟨h_step_22211, h_step_43203⟩ := aux_le_lem_7411 (card σ + r) g W D l'
  set z := aux_sym_5042 ε x V A ν with hz
  set w := Sum.elim (Sum.elim c₀ c') x with hw
  have hc : Sum.elim c₀ x = w ∘ Sum.map Sum.inl id := by
    funext k; rcases k with k | l <;> rfl
  have hcR : Sum.elim c₀ (x ∘ Sum.inl) = w ∘ Sum.map Sum.inl Sum.inl := by
    funext k; rcases k with k | l <;> rfl
  have poly : ∀ {n : ℕ} {y : F} (aux_sym_4191 : MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ), aux_sym_388 n aux_sym_4191 →
      n ≤ auxDef_1545 (card σ + r) g W D l' → y = aeval w aux_sym_4191 →
          AuxNs6360 (auxDef_1545 (card σ + r) g W D l') w y := by
    rintro n y aux_sym_4191 hP hn rfl
    exact aux_sym_3880 hB hn (aeval_lem_77 hB w hP)
  classical
  obtain ⟨hfin, h_step_40890⟩ := hL σ s 𝓛.s r W
  let T : AuxStruct121 σ s 𝓛.s r → Finset F := fun κ => insert (κ.aux_sym_363 z)
    (insert ((κ.aux_sym_5421 z D W l').1 / (κ.aux_sym_5421 z D W l').2.1)
      (Finset.univ.image (κ.auxDef_116 z) ∪ Finset.univ.image fun i =>
          (κ.aux_sym_201 z i).1 / (κ.aux_sym_201 z i).2.1))
  let U : Finset F := (Finset.univ.image (aux_sym_2944 z) ∪ {aeval x (aux_sym_343 fun i => subst c₀ (𝓛.ρ i)),
      (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
        else aux_sym_636 c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det,
      (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det}) ∪
          hfin.toFinset.biUnion T
  have hsub : P ⊆ ↑U := by
    rintro y ⟨-, ⟨k, rfl⟩ | rfl | rfl | rfl | ⟨κ, hκ, hy⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨κ, hfin.mem_toFinset.2 hκ.1, ?_⟩)
      rcases hy with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem
              (fun i => (κ.aux_sym_201 z i).1 / (κ.aux_sym_201 z i).2.1)
            (Finset.mem_univ i))))
  have h_step_13241 : ∀ κ, (T κ).card ≤ card σ + r + 3 + card (aux_sym_264 (σ ⊕ Fin r) r' r) := by
    intro κ
    refine (Finset.card_insert_le _ _).trans ((Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le))))).trans ?_)
    simp only [Finset.card_univ, Fintype.card_fin, hs]
    omega
  have hFc : U.card ≤ card (auxDef_35 (σ ⊕ Fin r) s 𝓛.s r') + 3 +
      hfin.toFinset.card * (card σ + r + 3 + card (aux_sym_264 (σ ⊕ Fin r) r' r)) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_le_three))
      (Finset.card_biUnion_le_card_mul _ _ _ fun κ _ => h_step_13241 κ))
  refine ⟨U.finite_toSet.subset hsub, ?_, ?_⟩
  · refine (Set.ncard_le_ncard hsub U.finite_toSet).trans ?_
    rw [Set.ncard_coe_finset]
    refine hFc.trans ?_
    have hK : hfin.toFinset.card ≤ auxDef_6097 (card σ + r) 𝓛.s W := by
      rw [← Set.ncard_eq_toFinset_card _ hfin]; exact h_step_40890
    have h1 := card_le_lem_309 𝓛 hs hs' hr'
    have h2 := card_le_lem_254 (r := r) hr'
    have h3 : card σ + r + 3 + card (aux_sym_264 (σ ⊕ Fin r) r' r) ≤ 8 * (card σ + r + 1) ^ 2 := by
      nlinarith
    have h4 := Nat.mul_le_mul hK h3
    unfold auxDef_12751
    generalize (card σ + r + 1) ^ 2 = M at *
    generalize auxDef_6097 (card σ + r) 𝓛.s W = K at *
    have h5 : 8 * M * (K + 1) = K * (8 * M) + 8 * M := by ring
    have aux_sym_10106 : 1 ≤ M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · simp [h] at h3
      · exact h
    omega
  · rintro y ⟨hy0, ⟨k, rfl⟩ | rfl | rfl | rfl | ⟨κ, hκ, hy⟩⟩
    · exact aux_sym_3880 hB h_step_22211 (card_lem_33 𝓛 ε c' x V A ν hB hT hS h_step_31185 hν k)
    · refine poly (Matrix.of fun i j : Fin r =>
        rename (Sum.map Sum.inl id) (pderiv (Sum.inr (Sum.inr j)) (𝓛.ρ i))).det
        (det_of_mvpoly_matrix_lem_9 hB _ fun i j => aux_sym_10023 hB (mvpoly_lem_307 hB (hS.2.2 i) _) _)
        (by simpa using h_step_43203 r (by omega)) ?_
      rw [aux_sym_343, AlgHom.map_det, AlgHom.map_det]
      congr 1
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_rename,
          mvpoly_aeval_eq_lem_48, ← hc]
    · refine poly (Matrix.of fun i j : σ => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
        else rename (Sum.map Sum.inl Sum.inl) (pderiv (Sum.inr j) (𝓛.R i)) :
          Matrix σ σ (MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)).det
        (det_of_mvpoly_matrix_lem_9 hB _ fun i j => ?_) (h_step_43203 _ (by omega)) ?_
      · dsimp only [Matrix.of_apply]
        split_ifs
        · exact aux_sym_413 hB _
        · exact mvpoly_lem_83 hB _
        · exact aux_sym_10023 hB (mvpoly_lem_307 hB (hS.2.1 i) _) _
      · rw [AlgHom.map_det]
        congr 1
        ext i j
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        split_ifs <;> simp [aeval_rename, aeval_eq_of_mvpoly_lem_60, ← hcR]
    · refine card_of_mvpoly_aeval_lem 𝓛 ε c' x V A ν hB hT hQ hS h_step_31185 hν hr' W D l' _
        (Matrix.of fun i j : σ => Sum.elim (fun a => X (Sum.inr (Sum.inr (Sum.inl (Sum.inl i, a)))))
          (fun b => X (Sum.inr (Sum.inr (Sum.inr (Sum.inl i, b))))) (span j) :
            Matrix σ σ (MvPolynomial (auxDef_35 (σ ⊕ Fin r) s 𝓛.s r') ℤ)).det 1
        (det_of_mvpoly_matrix_lem_9 hB (g := 1) _ fun i j => ?_) (aux_sym_413 hB _) ?_ ?_ hy0
      · dsimp only [Matrix.of_apply]
        cases span j <;> exact mvpoly_lem_226 hB _
      · have := Nat.mul_le_mul (show card σ ≤ card σ + r + 1 by omega)
          (show 1 + card σ ≤ 2 * g + (card σ + r) + 2 by omega)
        unfold auxDef_621
        omega
      · rw [map_one, div_one, AlgHom.map_det]
        congr 1
        ext i j
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        cases span j <;> simp [aux_sym_2944]
    · exact card_lem_60 𝓛 ε c' x V A ν hB hT hQ hN hC hS h_step_31185 hν hr' D W l' κ hκ hy0 hy

end aux_sym_5167.AuxNs108.AuxNs400
