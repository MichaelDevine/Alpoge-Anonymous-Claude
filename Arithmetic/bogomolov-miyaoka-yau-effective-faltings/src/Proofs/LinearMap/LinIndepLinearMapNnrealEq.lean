import Proofs.General.AuxLemmas933
import Proofs.General.CardLe3
import Proofs.General.AuxLemmas511
import Proofs.Finset.FinsetIff2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.aux_sym_1256
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)

namespace AuxNs3774

private theorem eq_of_nnreal_lem_44 {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a : σ × Fin n → ℝ≥0) :
    aux_sym_1573 S (aux_sym_3343 a a) 0 = √2 * aux_sym_1573 S a 0 := by
  unfold aux_sym_1573 aux_decl_973
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, aux_sym_3343, aux_decl_156]
  ring

private theorem aux_lem_12658 {τ : Type} [Fintype τ] (Z : τ → auxDef_263) : aux_sym_10349 Z Z 0 := by
  simp [aux_sym_10349, aux_sym_1256.aux_sym_297]

private theorem aux_lem_25871 {A : AuxStruct6} {𝒜 𝒜' σ σ' : Type} (P : A.aux_sym_7730) (w : σ → 𝒜 → A.AuxStruct4)
    (w' : σ' → 𝒜' → A.AuxStruct4) (hw : AuxNs6901 P w) (hw' : AuxNs6901 P w') : AuxNs6901 P (aux_sym_3491 w w') := by
  unfold AuxNs6901 AuxNs564 at *
  let f := (LinearEquiv.sumArrowLequivProdArrow 𝒜 𝒜' (aux_sym_1256.aux_sym_7932 (P.1 : ℕ))
    (aux_sym_1256.aux_sym_7932 (P.1 : ℕ))).symm.toLinearMap
  have key := (linearIndependent_inl_union_inr' hw hw').map' f (LinearEquiv.ker _)
  convert key using 1
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> simp [f, aux_sym_3491]

private theorem aux_lem_22589 {R 𝒮 𝒜 σ : Type} [Zero R] (w : σ → 𝒮 ⊕ 𝒜 → R) :
    (fun α => auxDef_4083 w α ∘ Sum.inr) =
      aux_sym_3491 (fun α => w α ∘ Sum.inr) (fun α => w α ∘ Sum.inr) := by
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> rfl

private theorem aux_lem_6089 {A : AuxStruct6} {𝒮 𝒜 σ : Type} (P : A.aux_sym_7730) (w : σ → 𝒮 ⊕ 𝒜 → A.AuxStruct4)
    (h : AuxNs6901 P fun α => w α ∘ Sum.inr) : AuxNs6901 P fun α => auxDef_4083 w α ∘ Sum.inr := by
  rw [aux_lem_22589]
  exact aux_lem_25871 P _ _ h h

private theorem aux_lem_1805 {A : AuxStruct6} {𝒮 𝒜 σ : Type} (P : A.aux_sym_7730) (w : σ → 𝒮 ⊕ 𝒜 → A.AuxStruct4)
    (h : AuxNs6901 P fun α => w α ∘ Sum.inr) : AuxNs6901 P (auxDef_4083 w) := by
  have h2 := aux_lem_6089 P w h
  unfold AuxNs6901 AuxNs564 at h2 ⊢
  exact LinearIndependent.of_comp
    (LinearMap.funLeft (aux_sym_1256.aux_sym_7932 (P.1 : ℕ)) (aux_sym_1256.aux_sym_7932 (P.1 : ℕ)) (Sum.inr : 𝒜 ⊕ 𝒜 → 𝒮 ⊕ 𝒜 ⊕ 𝒜)) h2

private theorem aux_lem_12453 {R 𝒮 𝒜 σ : Type} [CommRing R] [Fintype 𝒮] [Fintype 𝒜] (w : σ → 𝒮 ⊕ 𝒜 → R) :
    aux_sym_7624 (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inl α))))
      w (auxDef_4083 w ∘ Sum.inl) := by
  refine ⟨⟨fun _ _ => ?_, fun u => ⟨Sum.elim (fun s => u (.inl s)) (Sum.elim (fun α => u (.inr α)) 0), ?_⟩⟩,
    fun α v => ?_⟩
  · funext l; rcases l with l | l <;> rfl
  · funext l; rcases l with l | l <;> rfl
  · simp [aux_sym_198, Fintype.sum_sum_type, auxDef_4083]

private theorem aux_lem_21963 {R 𝒮 𝒜 σ : Type} [CommRing R] [Fintype 𝒮] [Fintype 𝒜] (w : σ → 𝒮 ⊕ 𝒜 → R) :
    aux_sym_7624 (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inr α))))
      w (auxDef_4083 w ∘ Sum.inr) := by
  refine ⟨⟨fun _ _ => ?_, fun u => ⟨Sum.elim (fun s => u (.inl s)) (Sum.elim 0 (fun α => u (.inr α))), ?_⟩⟩,
    fun α v => ?_⟩
  · funext l; rcases l with l | l <;> rfl
  · funext l; rcases l with l | l <;> rfl
  · simp [aux_sym_198, Fintype.sum_sum_type, auxDef_4083]

end AuxNs3774

theorem aux_lem_17286 : auxDef_7601 := by
  intro aux_sym_4862 transfer aux_sym_7429 aux_sym_10305 aux_sym_2777 A n K hK 𝒮 𝒜 σ _ _ _ _ _ _ Z₀ Z z₀ z I₀ I w a y e i c
    aux_sym_5944 h_step_41930 h_step_50784 h_step_42346 h_step_34781 hy hc
  obtain ⟨h_step_16083, hrep⟩ := hy
  obtain ⟨hComp, -, -, -, -, -, -, h_step_1208, h_step_20003, -, -, h_step_50189, -⟩ := aux_sym_5167.E.aux_lem_24737
  obtain ⟨V, I'', h_step_53010, hV⟩ := h_step_1208 (I₀ ∪ I) z
  have h_step_32633 : ∀ β, DependsOn (Sum.elim Z₀ Z β) ((I₀ ∪ I : Finset aux_sym_247) : Set aux_sym_247) := by
    rintro (s | α)
    · exact (h_step_50784 s).mono (Finset.coe_subset.2 Finset.subset_union_left)
    · exact (h_step_42346 α).mono (Finset.coe_subset.2 Finset.subset_union_right)
  have h_step_36678 : AuxNs6477 (Sum.elim Z₀ (Sum.elim Z V)) (Sum.elim z₀ (Sum.elim z z)) 0 := by
    have h := h_step_20003 (Sum.elim Z₀ Z) (Sum.elim z₀ z) 0 0 V (fun _ _ => 0) z (fun _ => 0) (I₀ ∪ I) I''
      hV h_step_53010 (fun _ => (dependsOn_const (0 : ℤ)).mono (Set.empty_subset _)) h_step_32633 aux_sym_5944 (fun _ => le_rfl)
      (by simp [aux_sym_297])
    have h2 : AuxNs6477 (Sum.elim (Sum.elim Z₀ Z) V) (Sum.elim (Sum.elim z₀ z) z) 0 := by simpa using h
    have h3 := hComp _ _ _ h2 (Equiv.sumAssoc 𝒮 𝒜 𝒜).symm.toEmbedding
    convert h3 using 1 <;> funext x <;> rcases x with s | α | α <;> first | rfl | simp [Equiv.sumAssoc]
  have hZc : AuxNs6477 Z z 0 := hComp _ _ _ aux_sym_5944 Function.Embedding.inr
  obtain ⟨g, h_step_55918, hoff⟩ := h_step_50189 Z V (I ∪ I'') 0
    (fun α => (h_step_42346 α).mono (Finset.coe_subset.2 Finset.subset_union_left))
    (fun α => (hV.1 α).mono (Finset.coe_subset.2 Finset.subset_union_right))
    (by rw [hV.2]; exact hZc.2)
  have h_step_20238 : Disjoint I₀ (I ∪ I'') :=
    Finset.disjoint_union_right.2 ⟨h_step_41930, h_step_53010.mono_left Finset.subset_union_left⟩
  have h_step_1592 : AuxNs5301 I₀ g :=
    aux_sym_1256.Renaming.eq_of_finset_lem_117 h_step_55918 h_step_20238.symm (aux_sym_1256.aux_sym_1069.of_finset_lem_354 I₀)
  have aux_sym_6142 : ∀ s, aux_decl_574 g (Z₀ s) = Z₀ s := fun s => aux_sym_1256.Renaming.eq_of_finset_lem_117 h_step_55918 h_step_20238.symm (h_step_50784 s)
  have h_step_45474 : ∀ α, DependsOn (Sum.elim Z V α) ((I ∪ I'' : Finset aux_sym_247) : Set aux_sym_247) := by
    rintro (α | α)
    · exact (h_step_42346 α).mono (Finset.coe_subset.2 Finset.subset_union_left)
    · exact (hV.1 α).mono (Finset.coe_subset.2 Finset.subset_union_right)
  have aux_sym_5343 : ∀ {τ : Type} [Fintype τ] (X : τ → auxDef_263), auxDef_1178 1 X = X :=
    fun X => funext fun _ => aux_sym_1256.AuxNs811.aux_eq_lem_11966 _
  have hQ : c ≤ K.Q ^ 200 := by
    have h_step_14821 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hK.fld_374]) (by norm_num)
    omega
  have aux_sym_8186 := aux_sym_2777 K hK
  have h_step_11664 : K.AuxNs1457 c (g • y) := (aux_sym_8186.mv g y h_step_16083.1).2.2.1 c h_step_16083
  have ht := transfer K.S y (g • y) (aux_sym_8186.low c y h_step_16083 hQ) (aux_sym_8186.low c (g • y) h_step_11664 hQ)
  refine ⟨g, V, I ∪ I'', h_step_1592, h_step_20238, h_step_45474, fun P => AuxNs3774.aux_lem_6089 P w (h_step_34781 P), h_step_36678, ⟨?_, ?_⟩,
    AuxNs3774.eq_of_nnreal_lem_44 K.S a⟩
  · have h := aux_sym_8186.box c c y (g • y) h_step_16083 h_step_11664 (by omega)
    rwa [show c + c + 1 = 2 * c + 1 by omega] at h
  · refine (aux_sym_4862 K.S).mono ((aux_sym_4862 K.S).and hrep ht.2.2) ?_ ?_
    · push_cast
      nlinarith [hK.aux_le_lem_2325, hK.aux_le_lem_9047]
    · rintro P hP ⟨hR, -, hd, -⟩
      have hF := AuxNs3774.aux_lem_1805 P w (h_step_34781 P)
      have mk := aux_sym_10305 K.S P (Sum.elim Z₀ Z) w a y e (i * K.π) hP hR
      have hl : K.S.AuxNs4076 P (Sum.elim Z₀ (Sum.elim Z V)) (auxDef_4083 w ∘ Sum.inl) a y e (i * K.π) := by
        have happ : aux_sym_387 (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inl α))))
            (Sum.elim Z₀ (Sum.elim Z V)) = Sum.elim Z₀ Z := by
          funext β ω; rcases β with s | α <;> rfl
        have := mk.carry (Sum.elim Z₀ (Sum.elim Z V)) _ _ 1 0 aux_sym_5944.1
          (by rw [aux_sym_5343, happ]; exact AuxNs3774.aux_lem_12658 _) (AuxNs3774.aux_lem_12453 w)
        simpa only [one_smul, sub_zero] using this
      have hr : K.S.AuxNs4076 P (Sum.elim Z₀ (Sum.elim Z V)) (auxDef_4083 w ∘ Sum.inr) a (g • y) e (i * K.π) := by
        have h_step_18213 : aux_sym_10349 (auxDef_1178 g (Sum.elim Z₀ Z))
            (aux_sym_387 (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inr α))))
              (Sum.elim Z₀ (Sum.elim Z V))) 0 := by
          have aux_sym_398 : (fun ω => ∃ β, auxDef_1178 g (Sum.elim Z₀ Z) β ω ≠
              aux_sym_387 (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inr α))))
                (Sum.elim Z₀ (Sum.elim Z V)) β ω) = fun ω => ∃ α, auxDef_1178 g Z α ω ≠ V α ω := by
            funext ω
            apply propext
            constructor
            · rintro ⟨s | α, h⟩
              · exact (h (congrFun (aux_sym_6142 s) ω)).elim
              · exact ⟨α, h⟩
            · rintro ⟨α, h⟩
              exact ⟨.inr α, h⟩
          unfold aux_sym_10349
          rw [aux_sym_398]
          exact hoff
        have := mk.carry (Sum.elim Z₀ (Sum.elim Z V)) _ _ g 0 aux_sym_5944.1 h_step_18213 (AuxNs3774.aux_lem_21963 w)
        simpa only [sub_zero] using this
      have hL : K.S.AuxNs4076 P (Sum.elim Z₀ (Sum.elim Z V)) (auxDef_4083 w)
          (aux_sym_3343 a (0 : σ × Fin n → ℝ≥0)) y e (i * K.π) := by
        refine ⟨hF, fun E hE => ?_⟩
        rw [((aux_sym_7429 K.S P (auxDef_4083 w) E hP hF hE.1).sub Sum.inl _ a Sum.inl_injective
          (fun _ _ => rfl) ?_).2]
        · exact hl.2 E hE
        · rintro ⟨α | α, j⟩ hx
          · exact absurd ⟨α, rfl⟩ hx
          · rfl
      have hR' : K.S.AuxNs4076 P (Sum.elim Z₀ (Sum.elim Z V)) (auxDef_4083 w)
          (aux_sym_3343 (0 : σ × Fin n → ℝ≥0) a) (g • y) e (i * K.π) := by
        refine ⟨hF, fun E hE => ?_⟩
        rw [((aux_sym_7429 K.S P (auxDef_4083 w) E hP hF hE.1).sub Sum.inr _ a Sum.inr_injective
          (fun _ _ => rfl) ?_).2]
        · exact hr.2 E hE
        · rintro ⟨α | α, j⟩ hx
          · rfl
          · exact absurd ⟨α, rfl⟩ hx
      have hsum := (aux_sym_10305 K.S P _ _ _ y e (i * K.π) hP hL).box _ (g • y) e K.S.aux_sym_79 hR' hd
      have hw : aux_sym_3343 a (0 : σ × Fin n → ℝ≥0) + aux_sym_3343 0 a = aux_sym_3343 a a := by
        funext x
        rcases x with ⟨α | α, j⟩ <;> simp [aux_sym_3343]
      rw [hw] at hsum
      exact (aux_sym_10305 K.S P _ _ _ _ _ _ hP hsum).aux_sym_3679 _ _ _
        (by rw [dist_self]; linarith [hK.aux_le_lem_3550]) le_rfl

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
