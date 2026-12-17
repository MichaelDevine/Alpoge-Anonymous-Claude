import Proofs.General.AuxLemmas933
import Proofs.General.CardLe3
import Proofs.Metric.DistFinset4
import Proofs.General.AuxLemmas511
import Proofs.ZMod.ZmodNnrealFinset

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

namespace AuxNs4398

theorem zmod_lem_62 {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have aux_sym_8036 : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 aux_sym_8036)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _

def finsetDef_71 (σ M : Type) (r : ℕ) :
    (σ → M) × ({l : σ × Finset (Fin r) // l.2 ≠ ∅} → M) ≃ (σ × Finset (Fin r) → M) where
  toFun p l := if h : l.2 = ∅ then p.1 l.1 else p.2 ⟨l, h⟩
  invFun f := (fun α => f (α, ∅), fun s => f s.1)
  left_inv _ := Prod.ext (funext fun _ => by simp) (funext fun s => dif_neg s.2)
  right_inv f := funext fun l => by
    dsimp only
    split_ifs with h
    exacts [congrArg f (Prod.ext rfl h.symm), rfl]

end AuxNs4398

theorem aux_lem_18229 : auxDef_5072 := by
  intro h_step_49001 hNames h_step_45265 h_step_14868 h_step_25942 A n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨h_step_5588, -, -, -, h_step_27642, -, -, -, -, -, -, -, -, -, -, -, -, h_step_19752, h_step_36607,
    -, -, -, -, h_step_30048, -, h_step_46275, -⟩ := aux_lem_24737
  have h_step_47896 : AuxNs96.zmodFinsetDef_26 := AuxNs96.aux_sym_8188.aux_sym_7357.aux_lem_4828 aux_lem_24737
  have aux_sym_1168 := h_step_45265 K dep τ hN hS
  have sl := h_step_14868 K dep τ hN hS
  have hπ : 0 < K.π := hN.aux_sym_10912.1
  have h_step_4503 := aux_sym_1256.aux_sym_1069.of_finset_lem_354
  have card : Fintype.card (AuxStruct196 dep) ≤ K.Q ^ 60 :=
    aux_sym_1168.card.2.2.trans (Nat.pow_le_pow_right (by linarith [hN.fld_374]) (by norm_num))
  have h_step_45715 := ((h_step_25942 K hN).1 _ _ 1 (h_step_5588 R.Z _ 0 R.aux_sym_662 ⟨fun α : AuxStruct196 dep => (.inr α, ∅), fun _ _ h => by simpa using h⟩)
    (fun _ => le_max_left _ _) (card.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))) le_rfl).1
  have h_step_35507 := ((h_step_25942 K hN).1 _ _ 1 (h_step_5588 _ _ 0 R.fld_1525 (Function.Embedding.subtype fun l => l.2 ≠ ∅))
    (fun _ => le_max_left _ _) ((Fintype.card_subtype_le _).trans (by
      rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ card)) le_rfl).1
  let u : ℤ := ((q : ℕ) : ℤ) ^ m
  let L : AuxStruct196 dep × K.C → auxDef_263 := fun β ω => aux_sym_387 (finsetDef_372 (aux_sym_3809 K dep τ u)) R.Z (aux_sym_363 K dep τ β.1, β.2) ω
  have h_step_6815 : aux_sym_10349 L (auxDef_1178 g R.F) (K.π / 4) :=
    h_step_30048 _ _ _ (h_step_27642 _ _ _ hoff fun (β : AuxStruct196 dep × K.C) v => v (aux_sym_363 K dep τ β.1, β.2))
  have L₀ : ∀ α ω, L (α, ∅) ω = aux_sym_3809 K dep τ u (fun x => R.Z (x, ∅) ω) (aux_sym_363 K dep τ α) := fun _ _ => by
    simp [L, aux_sym_387, finsetDef_372]
  have L₁ : ∀ l ω, l.2 ≠ ∅ → L l ω = R.F l ω := fun _ _ h => if_neg h
  change K.S.AuxNs6603 1 _
  refine (h_step_49001 K.S).mono ((h_step_49001 K.S).ne q) le_rfl fun P hP h_step_8840 => ?_
  obtain ⟨S₀, h_step_11691⟩ := h_step_35507 P hP
  obtain ⟨S, J, hS₁, aux_sym_10016, aux_sym_8429⟩ := hNames _ _ (R.I \ R.I₀ ∪ R.I') R.I₀ S₀ _ (fun l => R.side.2.1 _ _ l.2)
    (Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint, (R.aux_sym_9193.mono_left R.side.1).symm⟩) h_step_11691
  rw [Finset.disjoint_union_left] at aux_sym_10016
  obtain ⟨E₀, h_step_35869⟩ := h_step_45715 P hP
  obtain ⟨E, hE, hind⟩ := h_step_47896 _ _ (R.I ∪ J) R.I' E₀ _ R.fld_2982 (Finset.disjoint_union_left.2 ⟨R.aux_sym_9193, aux_sym_10016.2.symm⟩) h_step_35869
  have hq : IsUnit ((q : ℕ) : ZMod ((P.1 : ℕ) ^ n)) := AuxNs4398.zmod_lem_62 h_step_8840 n
  choose fs aux_sym_6822 using sl.fld_1544 u
  let e : aux_sym_1256.aux_sym_1069.finsetDef_426 (R.I ∪ J) → (AuxStruct196 dep → ZMod ((P.1 : ℕ) ^ n)) ≃ (AuxStruct196 dep → ZMod ((P.1 : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => if α.2 then Equiv.refl _ else
      (Units.mulLeft ((hq.unit ^ m) ^ top K τ (G.aux_sym_788.aux_sym_73 α.1))).trans
        (Equiv.addLeft (fs α.1 fun x => R.Z (.inl x, ∅) (aux_sym_383 (R.I ∪ J) c) : ℤ))
  obtain ⟨hU, hI⟩ := aux_sym_1256.Indep.aux_sym_4519 hE.1 hind e
  generalize h_step_20940 : (fun ω => e (aux_sym_1256.aux_sym_9859 (R.I ∪ J) ω) fun α => E α ω) = E₁ at hU hI
  have key : ∀ ω, (∀ α, E α ω = (R.Z (.inr α, ∅) ω : ℤ)) → ∀ α, E₁ ω α = (L (α, ∅) ω : ℤ) := by
    rintro ω h ⟨β, _ | _⟩
    · have hY : (fun x => R.Z (.inl x, ∅) (aux_sym_383 (R.I ∪ J) (aux_sym_1256.aux_sym_9859 (R.I ∪ J) ω))) =
          (fun α => R.Z (α, ∅) ω) ∘ Sum.inl := funext fun x => aux_sym_1256.aux_sym_1069.eq_of_finset_lem_437
            ((R.fld_878 x ∅).mono (Finset.coe_subset.2 Finset.subset_union_left)) ω
      rw [L₀, aux_sym_6822, ← h_step_20940, ← hY]
      simp [e, u, h]
    · rw [L₀, ← h_step_20940]
      exact h _
  have h_step_35111 : aux_sym_1256.auxDef_10189 (fun ω l => S l ω) (aux_sym_1256.aux_sym_9859 (R.I ∪ J)) := fun _ _ e => funext fun l =>
    aux_lem_31701 ((aux_sym_8429 l).mono (Finset.coe_subset.2 Finset.subset_union_right)) _ _ e
  let H : AuxStruct196 dep × K.C → aux_sym_1797 → ZMod ((P.1 : ℕ) ^ n) := fun l ω => AuxNs4398.finsetDef_71 _ _ _ (E₁ ω, fun l => S l ω) l
  have hH : zmodDef_125 ((P.1 : ℕ) ^ n) L H ((1 : ℕ) * K.π + (1 : ℕ) * K.π) := by
    refine ⟨aux_sym_1256.aux_sym_1069.aux_lem_17925 (aux_sym_1256.aux_sym_3104.2 ⟨hU, hS₁.1, hI.mono (fun _ _ e => e) h_step_35111⟩)
      (AuxNs4398.finsetDef_71 _ _ _), le_trans (le_trans (MeasureTheory.measureReal_mono fun ω hω => ?_)
        (MeasureTheory.measureReal_union_le _ _)) (add_le_add hE.2 hS₁.2)⟩
    by_contra hc
    obtain ⟨h₁, h₂⟩ := not_or.1 hc
    obtain ⟨⟨α, c⟩, hl⟩ := hω
    by_cases h : c = ∅
    · subst h
      exact hl (by simpa [H, AuxNs4398.finsetDef_71] using key ω (fun α => not_not.1 fun hα => h₁ ⟨α, hα⟩) α)
    · exact h₂ ⟨⟨(α, c), h⟩, fun hs => hl ((dif_neg h).trans (hs.trans (congrArg _ (L₁ (α, c) ω h).symm)))⟩
  have h_step_26162 := h_step_19752 _ _ _ H _ (K.π / 4) hH h_step_6815
  have hloc : ∀ β, Loc (auxDef_1178 g R.F β) := fun β => (R.aux_sym_662.1 (aux_sym_363 K dep τ β.1, β.2)).aux_decl_574 g
  have h_step_29921 := h_step_36607 _ (auxDef_1178 g R.F) H _ h_step_26162 hloc g⁻¹
  have h_step_14939 : auxDef_1178 g⁻¹ (auxDef_1178 g R.F) = R.F := by
    funext β
    change aux_decl_574 (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [h_step_14939] at h_step_29921
  refine ⟨fun l => aux_decl_574 g⁻¹ (H l), h_step_46275 _ _ _ _ _ h_step_29921 (by push_cast; linarith), _,
    aux_sym_1256.aux_sym_352 E₁ (aux_sym_1256.aux_sym_9859 (J \ R.I)), ((hI.mono (fun _ _ e => e) fun _ _ e => Prod.ext
      (aux_lem_31701 ((h_step_4503 _).mono (Finset.coe_subset.2 (Finset.sdiff_subset.trans Finset.subset_union_right))) _ _ e)
      (aux_lem_31701 ((h_step_4503 _).mono (Finset.coe_subset.2 Finset.subset_union_left)) _ _ e)).aux_lem_58
      (aux_sym_1256.of_finset_lem_76 (h_step_4503 _) (h_step_4503 _) Finset.sdiff_disjoint)).1, fun h k hV l => ?_⟩
  have h_step_9913 : AuxNs5301 J h := funext fun ω => funext fun x => by
    by_cases hx : x.1 ∈ R.I
    · exact congrFun (congrFun k ω) ⟨x, not_not.1 fun h₀ =>
        Finset.disjoint_left.1 aux_sym_10016.1 (Finset.mem_sdiff.2 ⟨hx, h₀⟩) x.2⟩
    · exact congrFun (congrArg Prod.snd (congrFun hV ω)) ⟨x, Finset.mem_sdiff.2 ⟨x.2, hx⟩⟩
  rw [show aux_decl_574 g (aux_decl_574 g⁻¹ (H l)) = H l from congrArg (aux_decl_574 · (H l)) (mul_inv_cancel g)]
  exact funext fun ω => congrArg (AuxNs4398.finsetDef_71 _ _ _ · l)
    (Prod.ext (congrArg Prod.fst (congrFun hV ω) :) (funext fun s => congrFun (h_step_9913.eq_of_finset_lem_117 (aux_sym_8429 s)) ω))

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
