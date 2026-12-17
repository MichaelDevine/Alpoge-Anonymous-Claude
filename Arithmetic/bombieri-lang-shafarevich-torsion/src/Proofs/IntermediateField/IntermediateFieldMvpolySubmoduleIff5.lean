import Proofs.IntermediateField.IntermediateFieldMvpolyComplex3
import Proofs.IntermediateField.IntermediateFieldIdealLocalRingMem
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly70
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs5783
open GT aux_sym_9017.AuxNs5783
open IntermediateField (adjoin adjoin_le_iff)
open Set (range range_subset_iff)
open MvPolynomial (aeval eval)

theorem aux_decl_300 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_6199 : aux_sym_4033.aux_sym_7037.computableDef_20) (rel : AuxNs2186.auxDef_3761) (aux_sym_4886 : AuxNs2186.auxDef_14138) (aux_sym_2134 : AuxNs2186.auxDef_4428) : aux_sym_4033.aux_sym_7037.aux_sym_7783 fun σ C => σ ≤ C ∧ aux_sym_9017.auxDef_8165 fun k _ =>
    ∀ (L W : Type) [Field L] [Field W] [Algebra k L] [Algebra k W], ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (ξ : Fin N → L), aux_sym_9017.AuxStruct27.AuxNs200 σ X →
      (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → adjoin k (range ξ) = ⊤ → AuxNs345 σ k W → Nonempty (W →ₐ[k] L) →
      ∃ w : Fin C → W, adjoin k (range w) = ⊤ ∧ ∀ j : W →ₐ[k] L, ∃ (a : Fin C → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
        (∀ i, (a i).totalDegree ≤ C) ∧ b.totalDegree ≤ C ∧ ∀ i, j (w i) = aeval ξ (a i) / aeval ξ b := by
  obtain ⟨r, cr, hr⟩ := rel
  obtain ⟨u, aux_sym_1945, hu⟩ := aux_sym_4886
  have ci : Computable fun σ : ℕ => σ := Computable.id
  have cn : ∀ c : ℕ, Computable fun _ : ℕ => c := fun c => Computable.const c
  obtain ⟨ω, h_step_52041, hω⟩ : ∃ ω : ℕ → ℕ, Computable ω ∧ ∀ σ, (σ + 2) * (σ + 1) ^ 2 ≤ ω σ :=
    ⟨_, ((aux_sym_6199 _ _).2 ((aux_sym_6199 _ _).2 ci (cn 2)).1 ((aux_sym_6199 _ _).2 ((aux_sym_6199 _ _).2 ci (cn 1)).1 (cn 2)).2.2.1).2.1, fun _ => le_rfl⟩
  obtain ⟨c, cc, hc⟩ : ∃ c : ℕ → ℕ, Computable c ∧ ∀ σ, c σ = u (σ + ω σ + r σ) :=
    ⟨_, aux_sym_1945.comp ((aux_sym_6199 _ _).2 ((aux_sym_6199 _ _).2 ci h_step_52041).1 cr).1, fun _ => rfl⟩
  obtain ⟨C, aux_sym_6769, hC⟩ : ∃ C : ℕ → ℕ, Computable C ∧ ∀ σ, σ ≤ C σ ∧ c σ ≤ C σ ∧ (c σ + 1) ^ σ ≤ C σ :=
    ⟨_, ((aux_sym_6199 _ _).2 ((aux_sym_6199 _ _).2 ci cc).1 ((aux_sym_6199 _ _).2 ((aux_sym_6199 _ _).2 cc (cn 1)).1 ci).2.2.1).1, fun _ =>
      ⟨(Nat.le_add_right _ _).trans (Nat.le_add_right _ _), (Nat.le_add_left _ _).trans (Nat.le_add_right _ _), Nat.le_add_left _ _⟩⟩
  refine ⟨C, aux_sym_6769, fun σ => ⟨(hC σ).1, ?_⟩⟩
  rintro k _ _ _ L W _ _ _ _ N hN X ξ cut gp aux_sym_5862 ⟨n, z, D, m, g, tb, aux_sym_3558, m0, h_step_28114, aux_sym_6713, r1, r2⟩ ⟨j₀⟩
  have hu' := hu (σ + ω σ + r σ) N (by omega) (ω σ) (by omega)
  rw [← hc] at hu'
  obtain ⟨a, a1, a2⟩ : ∃ a : Fin σ → MvPolynomial (Fin N) k, (∀ i, (a i).totalDegree ≤ σ) ∧ ∀ i, ∃ l, a l = MvPolynomial.X i :=
    ⟨fun i => if h : i.1 < N then MvPolynomial.X ⟨i, h⟩ else 0, fun i => by
      beta_reduce
      split_ifs
      · rw [MvPolynomial.totalDegree_X]; exact i.pos
      · simp, fun i => ⟨⟨i, i.2.trans_le hN⟩, dite_eq_left i.2⟩⟩
  have aux_sym_1168 := hr σ k N hN X L ξ a 1 cut gp a1 (by simp)
  have sl : aux_sym_9017.aux_sym_251 k ξ ≤ Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ (1 : MvPolynomial (Fin N) k)) :=
    Submodule.span_mono (range_subset_iff.2 fun i => by
      obtain ⟨l, hl⟩ := a2 i
      exact ⟨l, by simp [hl]⟩)
  have key : ∀ j : W →ₐ[k] L, (n ≤ N ∧ aux_sym_9017.AuxNs15 k W) ∧ ∃ d ≠ (0 : L), ∀ g ∈ aux_sym_9017.aux_sym_4644 D (ω σ),
      ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ c σ ∧ aeval ξ P = d * j g := fun j => by
    letI : Algebra W L := j.toRingHom.toAlgebra
    haveI : IsScalarTower k W L := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
    obtain ⟨nN, ι, _, _, y, E, φ, aux_sym_4243, aux_sym_6682, aux_sym_5027, h⟩ := pull aux_sym_7649 (fun O o => aux_sym_9017.aux_sym_7871.aux_sym_3341 O o _) ξ aux_sym_5862 tb aux_sym_3558
    have cd : Fintype.card ι ≤ N := by
      choose f hf using fun s => aux_sym_6682 (Set.mem_range_self s)
      have := Fintype.card_le_of_injective f fun a b h => aux_sym_4243.tb.1.injective (by rw [← hf, ← hf, h])
      rwa [Fintype.card_fin] at this
    obtain ⟨d, d0, hd⟩ := hu' k L aux_sym_4243.fg ι y E aux_sym_4243 ξ aux_sym_6682 aux_sym_5862 fun θ hθ => opt aux_sym_4243.tb θ fun s e aux_sym_2268 => by
      have ce := Fintype.card_congr e
      rw [Fintype.card_fin, Fintype.card_option] at ce
      obtain ⟨A, aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ := aux_sym_1168 s (by rw [Fintype.card_fin]; omega) _ (fun i => sl (by
        show Option.elim (e i) θ y ∈ _
        rcases e i with _ | s
        · exact hθ
        · exact Submodule.subset_span (aux_sym_6682 ⟨s, rfl⟩))) aux_sym_2268
      exact ⟨A, aux_sym_3389, aux_sym_8407.trans (Nat.le_add_left _ _), aux_sym_6691⟩
    refine ⟨⟨nN, aux_lem_4182 (K := L) tb (aux_sym_9017.aux_sym_7871.aux_lem_15138 (aux_sym_6179 _ aux_sym_4243.fg))⟩, d * φ ^ ω σ, mul_ne_zero d0 (pow_ne_zero _ aux_sym_5027), fun g hg => ?_⟩
    obtain ⟨P, p, q⟩ := aux_sym_9765 ξ _ _ (hd _ (h _ g (aux_decl_305 (aux_sym_9017.aux_iff_lem_279.1 hg))))
    exact ⟨P, p, q.trans (mul_assoc _ _ _).symm⟩
  obtain ⟨⟨nN, fg⟩, d₀, d0, h0⟩ := key j₀
  have aux_sym_4243 : aux_sym_9017.AuxStruct153 z D := ⟨fg, tb, fun a b => congrFun (congrFun aux_sym_3558 a) b⟩
  have gen := aux_sym_2134 k W fg (Fin n) z D aux_sym_4243 aux_sym_3431 m m0 ⟨Fin n, inferInstance, _, z, D, aux_sym_4243, g, aux_sym_6713, aux_lem_17886 r1 r2⟩ (ω σ) (by
    rw [Fintype.card_fin]
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)).trans (hω σ))
  obtain ⟨f1, f2⟩ := aux_lem_5062 _ j₀ d0 h0
  obtain ⟨s, g₀, hs, hg, aux_sym_8248⟩ := aux_sym_6351 (aux_sym_9017.aux_sym_4644 D (ω σ)) (f2.trans ((Nat.pow_le_pow_right (Nat.succ_pos _) hN).trans (hC σ).2.2)) gen
  refine ⟨_, aux_sym_8248, fun j => ?_⟩
  obtain ⟨-, d, d1, h⟩ := key j
  choose P p1 p2 using h
  refine ⟨fun i => P _ (hs i), P _ hg, fun i => (p1 _ _).trans (hC σ).2.1, (p1 _ _).trans (hC σ).2.1, fun i => ?_⟩
  beta_reduce
  rw [p2, p2, mul_div_mul_left _ _ d1, map_div₀]

theorem aux_lem_246 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_6199 : aux_sym_4033.aux_sym_7037.computableDef_20) (rel : AuxNs2186.auxDef_3761) (aux_sym_4886 : AuxNs2186.auxDef_14138) (aux_sym_2134 : AuxNs2186.auxDef_4428) : AuxNs2186.auxDef_1820 := by
  obtain ⟨C, aux_sym_6769, h⟩ := aux_decl_300 aux_sym_7649 aux_sym_6199 rel aux_sym_4886 aux_sym_2134
  refine ⟨C, aux_sym_6769, fun σ => ?_⟩
  rintro k _ _ _ N hN X cut ⟨L, _, _, ξ, W, gp, le, ne, lv⟩
  obtain ⟨K, aux_sym_444, aux_sym_5862, ev⟩ := aux_sym_370 (k := k) ξ
  have le' : W ≤ K := le.trans (adjoin_le_iff.2 (range_subset_iff.2 fun i => by
    rw [← MvPolynomial.aeval_X (R := k) ξ i, ← ev]
    exact Subtype.property _))
  have aux_sym_3426 : ∀ P, aeval aux_sym_444 P = 0 ↔ ∀ x ∈ X, eval x P = 0 := fun P => by
    rw [← gp, ← ev]
    exact Subtype.ext_iff
  obtain ⟨w, aux_sym_8248, hw⟩ := (h σ).2 k K W N hN X aux_sym_444 cut aux_sym_3426 aux_sym_5862 lv ⟨IntermediateField.inclusion le'⟩
  obtain ⟨a, b, a1, aux_sym_8407, e⟩ := hw (IntermediateField.inclusion le')
  obtain ⟨n, z, D, m, g, tb, aux_sym_3558, m0, h_step_28114, r⟩ := lv
  refine ⟨L, _, _, ξ, a, b, W, gp, a1, aux_sym_8407, ?_, ne, n, z, D, m, g, tb, aux_sym_3558, m0, h_step_28114.trans (h σ).1, r⟩
  have q := congrArg IntermediateField.lift aux_sym_8248
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp] at q
  refine q.symm.trans (congrArg (fun x => adjoin k (range x)) (funext fun i => ?_))
  rw [← ev, ← ev]
  exact congrArg Subtype.val (e i)
end AuxNs2186.AuxNs5783
