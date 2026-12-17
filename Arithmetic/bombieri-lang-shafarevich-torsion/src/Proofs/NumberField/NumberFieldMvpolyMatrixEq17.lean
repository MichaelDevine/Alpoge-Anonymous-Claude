import Proofs.MvPolynomial.MvpolyComplex2
import Proofs.NumberField.NumberFieldDerivationMvpoly23
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module aux_sym_4033 aux_sym_4033.aux_sym_7037 aux_sym_7646.E aux_sym_7646.B aux_sym_7646.E.aux_sym_9345
open aux_sym_7646.E.AuxNs2217 (aux_sym_178 aux_sym_9171 aux_sym_7063)
open Fintype (card)
namespace aux_sym_7646.C
theorem AuxNs474.aux_decl_78 {N c : ℕ} {A B J : Type} [CommRing A] [CommRing B] [Fintype J] (ψ : A →+* B) (G : J → aux_sym_123 N A) :
    (∀ q : _ → aux_sym_123 N A, map ψ (∑ j, q j * aux_sym_178 c G j) = ∑ j, map ψ (q j) * aux_sym_178 c (aux_sym_10091 ψ G) j) ∧ (∀ l (e : ℕ), map ψ (X l ^ e : aux_sym_123 N A) = X l ^ e) ∧ ∀ n e, aux_sym_7111 (aux_sym_178 c (aux_sym_10091 ψ G)) n e = (aux_sym_7111 (aux_sym_178 c G) n e).map ψ := by
  have e : ∀ j, aux_sym_178 c (aux_sym_10091 ψ G) j = map ψ (aux_sym_178 c G j) := fun j => (aux_sym_9171 ψ G j).symm
  exact ⟨fun q => by simp only [map_sum, map_mul, e], fun l e => by rw [map_pow, map_X], fun n k => Matrix.ext fun α p => by
    simp only [Matrix.map_apply, aux_sym_7111, Matrix.of_apply, ← coeff_map, map_mul, map_monomial, map_one, e]⟩
theorem AuxNs474.hom (o : AuxStruct259) {N c d q : ℕ} {A : Type} [CommRing A] {G : Fin q → aux_sym_123 N A} (h : ∀ j, (G j).IsHomogeneous d) (j) : (aux_sym_178 c G j).IsHomogeneous (aux_sym_8253 c d j) := by
  obtain j | j := j
  · rw [aux_sym_178, aux_sym_8253, Sum.elim_inl, Sum.elim_inl]
    exact h j
  · rw [aux_sym_178, aux_sym_8253, Sum.elim_inr, Sum.elim_inr]
    exact (o.gen N A _ _).2.2.1 d c h _ _
theorem AuxNs474.aux_sym_332 (o : AuxStruct259) {N c : ℕ} {A J : Type} [CommRing A] [Fintype J] {G : J → aux_sym_123 N A} : AuxNs257 c G ↔ ∀ (k : Type) [Field k] (φ : A →+* k) x, ¬ aux_sym_7508 (gen (aux_sym_178 c G)) φ x := by
  refine forall₄_congr fun k _ φ x => ?_
  rw [((o.gen N A _ _).1 k φ x).1, ((o.gen N A _ _).1 k φ x).1, Sum.forall, Prod.forall, ← and_assoc, not_and]
  simp only [aux_sym_178, Sum.elim_inl, Sum.elim_inr, not_forall, ne_eq]
theorem AuxNs474.aux_sym_62 (o : AuxStruct259) (N c e : ℕ) (K L J : Type) [Field K] [Field L] [Fintype J] (φ : K →+* L) (G : J → aux_sym_123 N K) :
    (∀ Z, auxDef_13723 Z c e G → auxDef_13723 (φ '' Z) c e (aux_sym_10091 φ G)) ∧ ∀ (O : ValuationSubring K) (Z : Set L), Z ⊆ φ '' O → auxDef_13723 Z c e (aux_sym_10091 φ G) → auxDef_3249 c O G := by
  have i : ∀ {Z} {f : aux_sym_123 N K}, AuxStruct101 Z e f → AuxStruct101 (φ '' Z) e (map φ f) := fun {_ f} a =>
    ⟨(Finset.sup_mono (support_map_subset φ f)).trans a.1, fun α => ⟨_, a.2 α, (coeff_map φ f α).symm⟩⟩
  refine ⟨fun Z h => ⟨fun j => i (h.1 j), fun l => (h.2 l).elim fun q a => ⟨fun j => map φ (q j), fun j => i (a.1 j), ?_⟩⟩, fun O Z aux_sym_6682 h => ?_⟩
  · exact ((aux_decl_78 (c := c) φ G).2.1 l e).symm.trans ((congrArg (map φ) a.2).trans ((aux_decl_78 φ G).1 q))
  let ψ : O →+* L := φ.comp O.subtype
  replace aux_sym_6682 : Z ⊆ Set.range ψ := fun x a => (aux_sym_6682 a).elim fun y b => ⟨⟨y, b.1⟩, b.2⟩
  choose G₀ e0 using fun j => aux_sym_7063 ψ fun α => aux_sym_6682 ((h.1 j).2 α)
  refine ⟨G₀, funext fun j => map_injective φ φ.injective ((map_map O.subtype φ (G₀ j)).trans (e0 j)), (aux_sym_332 o).2 fun k _ χ x on => ?_⟩
  obtain ⟨l, xl⟩ := Function.ne_iff.1 on.1
  rw [← show aux_sym_10091 ψ G₀ = aux_sym_10091 φ G from funext e0] at h
  obtain ⟨q, a, b⟩ := h.2 l
  choose q₀ eq using fun j => aux_sym_7063 ψ fun α => aux_sym_6682 ((a j).2 α)
  obtain rfl : (fun j => map ψ (q₀ j)) = q := funext eq
  have u : X l ^ e = ∑ j, q₀ j * aux_sym_178 c G₀ j := map_injective ψ (φ.injective.comp O.subtype_injective)
    (((aux_decl_78 (c := c) ψ G₀).2.1 l e).trans (b.trans ((aux_decl_78 ψ G₀).1 q₀).symm))
  have := on.2 _ (u.symm ▸ sum_mem fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j)) : X l ^ e ∈ gen (aux_sym_178 c G₀))
  rw [eval₂_pow, eval₂_X] at this
  exact pow_ne_zero e xl this
open AuxNs474 in
theorem aux_lem_22227 : AuxStruct259 → numberFieldRingHomDef_8 := by
  refine fun o => ⟨aux_sym_62 o, ?_⟩
  obtain ⟨f, hf, aux_sym_490⟩ := o.fld_2266
  obtain ⟨g, hg, aux_sym_9323⟩ := o.fld_871
  obtain ⟨C₀, hC, k⟩ := aux_decl_406 o.fld_1204 hf hg
  refine ⟨C₀, hC, fun σ N c d q M K _ _ G sz M0 hG go => ?_⟩
  obtain ⟨e, u, p, m, he, -, hp, hm, hc⟩ := k σ
  generalize C₀ σ = C' at hc ⊢
  have aux_sym_3314 : ∀ j : Fin q ⊕ (Fin c → Fin q) × (Fin c → Fin N), aux_sym_8253 c d j ≤ σ * σ + σ := Sum.forall.2 ⟨fun _ => (by omega : d ≤ _),
    fun _ => (Nat.mul_le_mul (by omega : c ≤ σ) (by omega : d - 1 ≤ σ)).trans le_self_add⟩
  have v6 : ∀ x ≤ e + 1, ∀ y ≤ σ, x ^ y ≤ p := fun x a y b => hp ▸ (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) b)
  have h_step_35123 : ∀ x ≤ e, card (aux_sym_5412 N x) ≤ p := fun x a => (aux_sym_1184 _ fun α h => aux_le_lem_10334 ⟨α, h⟩).trans (v6 _ (by omega) _ (by rw [Fintype.card_fin]; omega))
  have aux_sym_2416 : card (aux_sym_5412 N e) + card (Σ j : Fin q ⊕ (Fin c → Fin q) × (Fin c → Fin N), aux_sym_5412 N (e - aux_sym_8253 c d j)) ≤ m := by
    rw [Fintype.card_sigma, hm]
    refine add_le_add ((h_step_35123 e le_rfl).trans le_add_self) ((Finset.sum_le_card_nsmul _ _ _ fun j _ => h_step_35123 _ (Nat.sub_le _ _)).trans (Nat.mul_le_mul_right p ?_))
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact add_le_add (by omega) (Nat.mul_le_mul (v6 _ (by omega) _ (by omega)) (v6 _ (by omega) _ (by omega)))
  obtain ⟨H, hH⟩ := Finite.exists_le fun a : _ × _ => Real.exp (Height.logHeight₁ (aux_sym_7111 (aux_sym_178 c G) (fun j => e - aux_sym_8253 c d j) e a.1 a.2))
  obtain ⟨B, e2, r2⟩ := aux_sym_9323 m _ _ K (aux_sym_7111 (aux_sym_178 c G) (fun j => e - aux_sym_8253 c d j) e) M (max 1 H) aux_sym_2416 M0 (le_max_left _ _)
    (fun i j => aux_sym_1183.mono (o.fld_2969 K _).1 ((hH (i, j)).trans (le_max_right _ _))) fun O h => by
    obtain ⟨G₀, rfl, rk⟩ := go O h
    rw [(aux_decl_78 _ G₀).2.2]
    refine aux_sym_90 O _ ?_
    rw [← (aux_decl_78 _ G₀).2.2]
    have hm := hom (c := c) o (G := aux_sym_10091 (IsLocalRing.residue O) G₀) fun j => (IsHomogeneous.of_map (φ := G₀ j) O.subtype_injective (hG j)).map _
    replace rk := (((o.gen N O _ _).2.2.2 _ (IsLocalRing.residue O)).2.2.1 c).1 rk
    exact aux_sym_3014 _ _ fun α => (((o.gen N _ _ _).2.1 _ hm).2.2 _ (aux_sym_490 _ N (by omega) _ _ _ _ (fun j => ⟨hm j, aux_sym_3314 j⟩) ((AuxNs474.aux_sym_332 o).1 rk) e (by omega) _
      (isHomogeneous_monomial _ (aux_sym_1403.1 α.2))) e (isHomogeneous_monomial _ (aux_sym_1403.1 α.2))).imp fun _ x => ⟨fun j => (x.1 j).1, x.2⟩
  obtain ⟨y, aux_sym_2778, y2⟩ := aux_sym_6499 (c := C') (Sum.elim (fun a : Fin q × aux_sym_5412 N d => (G a.1).coeff a.2.1) (Function.uncurry B)) (by
      have x1 := Nat.mul_le_mul (by omega : q ≤ m) ((h_step_35123 d (by omega)).trans (by omega : p ≤ m))
      have aux_sym_9368 := Nat.mul_le_mul (le_add_self.trans aux_sym_2416) (le_self_add.trans aux_sym_2416)
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod (Sigma _), Fintype.card_fin q]
      omega)
  refine ⟨e, by omega, y, ⟨fun j => ⟨(hG j).totalDegree_le.trans (by omega), fun α => or_iff_not_imp_left.2 fun n =>
    aux_sym_2778 (.inl (j, ⟨α, aux_sym_1403.2 (by_contra fun z => n ((hG j).coeff_eq_zero z))⟩))⟩, fun l => ⟨_, fun j => ⟨(aux_sym_7115 _).totalDegree_le.trans
      (Nat.sub_le _ _), fun γ => (aux_decl_38 _ γ).imp_right fun ⟨β, q⟩ => q ▸ aux_sym_2778 (.inr (⟨j, β⟩, _))⟩, X_pow_eq_monomial.trans (aux_sym_3958 _ _ (fun j => ⟨hom o hG j,
        Nat.sub_add_cancel ((aux_sym_3314 j).trans (by omega))⟩) e2 ⟨.single l e, aux_sym_1403.2 (Finsupp.degree_single _ _)⟩)⟩⟩, fun O h i => ?_⟩
  obtain z | ⟨a | a, z⟩ := y2 i
  · exact z ▸ O.zero_mem
  · obtain ⟨G₀, rfl, -⟩ := go O h
    exact Set.mem_of_eq_of_mem (z.symm.trans (coeff_map O.subtype (G₀ a.1) _)) ((G₀ a.1).coeff a.2.1).2
  · exact Set.mem_of_eq_of_mem z.symm ((r2 _ _).2 O h)
end aux_sym_7646.C
