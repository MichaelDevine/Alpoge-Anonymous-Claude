import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq39

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N

theorem aux_lem_11409 (G : AuxStruct184) (l : aux_sym_3875) (k : aux_sym_6675) (b : aux_sym_10213) (ju : complexDistDef_21) (aux_sym_7230 : aux_sym_8091) : finsetCardDef_18 := fun g =>
    AuxNs1460.mono (AuxNs1460.aux_decl_400 (AuxNs1460.aux_decl_400 (AuxNs1460.aux_decl_400 (b.fld_134 g) (b.fld_2453 g)) (ju g)) (aux_sym_7230 g))
    fun M M0 ⟨⟨⟨⟨c, 𝒯, hg⟩, ha⟩, ju⟩, aux_sym_7230⟩ r 𝔲 D g₁ r₁ V ε hV hε => by
  classical
  have aux_sym_9404 := b.aux_sym_9596 g r M c 𝒯 hg
  have hs := (ha r 𝔲 D).1
  obtain ⟨c₁, _, hg₁⟩ := (b.fld_134 g₁).choose_spec.2 _ (b.fld_134 g₁).choose_spec.1 dvd_rfl
  have c0 := lt_min hg.red.1 hg₁.red.1
  obtain ⟨Γ, hΓ⟩ := aux_sym_9404.fin
  obtain ⟨⟨𝒮, s0, s1⟩, s2⟩ := b.fld_1274 g r M c 𝒯 hg 𝔲 D
  have := s0.fintype
  obtain ⟨N₀, aux_sym_1524⟩ := aux_iff_lem_1099 G l D.symm g₁ r₁
  obtain ⟨B, hB⟩ : ∃ B, ∀ U (T : aux_sym_3628 (g₁ + g + (r₁ + r))), aux_sym_5170 U T < B ∧ aux_sym_10299 U T < B := ⟨_ + _ + 1, fun U T =>
    ⟨Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_self_add), Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_add_self)⟩⟩
  have h_step_20903 : ∀ γ : Γ.filter AuxNs3229, AuxNs3229 γ.1 := fun γ => (Finset.mem_filter.1 γ.2).2
  choose Z aux_sym_5944 using fun (γ : Γ.filter AuxNs3229) (Z : 𝒮) => mem_of_finset_lem_73 G l aux_sym_9404 Z.1 (h_step_20903 γ)
  choose C hC using fun x : (Γ.filter AuxNs3229 × 𝒮) × Fin B × Fin B => complex_dist_le_lem_7 G l k b M0 hg (ha r 𝔲 D)
    (eq_of_finset_lem_261 G b hg D (h_step_20903 x.1.1) hV).1 (Z x.1.1 x.1.2) g₁ r₁ c0 hε x.2.1 x.2.2
  refine ⟨(∑ x, C x) * (1 + N₀ : ℕ) ^ ε, fun s hs' n N S aux_sym_10678 h1 h2 h3 => ?_⟩
  obtain ⟨γ₁, r1, r2⟩ := (l.fld_558 g₁ r₁).2.2.2.2.2.2 _ (fun τ h => (hg₁.red.2 τ h).imp fun _ => aux_lem_17362 c0 (min_le_right _ _)) s hs'
  rw [mul_assoc, ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul] at h3
  obtain ⟨x, S', t1, t2, aux_sym_9222⟩ := aux_sym_6291 C (fun x p => ∃ q ∈ aux_sym_10858 g r, aux_sym_5591 (D.θ p) (D.θ q) ∧ aux_sym_47 x.1.1.1.1 q ∈ (Z x.1.1 x.1.2).AuxStruct4 ∧
      auxDef_12497 (min c c₁) (aux_sym_47 x.1.1.1.1 q) ∧ aux_sym_47 x.1.1.1.1 q ∈ aux_sym_47 x.1.1.1.1 '' V ∩ (Z x.1.1 x.1.2).Z ∧
      D.aux_sym_3558 (D.aux_sym_251 (aux_sym_47 x.1.1.1.1 q)) = n ∧ ∃ 𝔥, aux_sym_7570 𝔥 (aux_sym_2836 (aux_sym_47 γ₁.1 s) (aux_sym_47 x.1.1.1.1 q)) ∧ aux_sym_1601 𝔥 ((1 + N₀) * N) ∧
        aux_sym_5170 (aux_sym_13 𝔥) (aux_sym_2836 (aux_sym_47 γ₁.1 s) (aux_sym_47 x.1.1.1.1 q)) = x.2.1 ∧ aux_sym_10299 (aux_sym_13 𝔥) (aux_sym_2836 (aux_sym_47 γ₁.1 s) (aux_sym_47 x.1.1.1.1 q)) = x.2.2 ∧
        ∀ T ∈ aux_sym_10858 g r, aux_sym_7570 𝔥 (aux_sym_2836 (aux_sym_47 γ₁.1 s) T) → T ∈ D.aux_sym_251 (aux_sym_47 x.1.1.1.1 q)) (fun p hp => by
    obtain ⟨a1, a2, 𝔥, a3, aux_sym_6438, aux_sym_6135⟩ := h1 p hp
    have m := aux_sym_4359 hV a1
    obtain ⟨Y, aux_sym_8407, aux_sym_6691⟩ := s1 p m
    obtain ⟨aux_sym_5404, -, -, _, -, aux_sym_9087⟩ := s2 Y p aux_sym_6691
    obtain ⟨-, n1, -, aux_sym_6544⟩ := ((l.fld_1691 g r).2.2 p m).2.2.2.2.2 𝔲 D.symm
    obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ : ∃ q ∈ aux_sym_179 (aux_decl_215 g 𝔲) p, q ∈ Y.Z :=
      ⟨_, aux_sym_6544.ge ⟨_, (aux_sym_9087.self_of_nhdsWithin m).1, rfl⟩, (aux_sym_9087.self_of_nhdsWithin m).2⟩
    obtain ⟨γ, g1, g2⟩ := (l.fld_558 g r).2.2.2.2.2.2 _ (fun τ h => (hg.red.2 τ h).imp fun _ => aux_lem_17362 c0 (min_le_left _ _)) q aux_sym_1323.1
    obtain ⟨γ', aux_sym_8244, aux_sym_10718, aux_sym_1654⟩ := (hΓ γ g1).2
    have aux_sym_4651 := aux_sym_9938 G l (aux_sym_9218 l aux_sym_1654) aux_sym_1323.1
    have aux_sym_421 : aux_sym_47 γ'.1 (aux_sym_47 (γ'⁻¹ * γ).1 q) = aux_sym_47 γ.1 q := by
      rw [← aux_sym_10662 G l (aux_sym_9218 l aux_sym_1654) aux_sym_10718 aux_sym_1323.1, mul_inv_cancel_left]
    have aux_sym_9160 := (D.sep p m _ aux_sym_4651).2 ⟨_, aux_sym_1654, q, aux_sym_1323, rfl⟩
    have aux_sym_712 := aux_sym_5944 ⟨γ', Finset.mem_filter.2 ⟨aux_sym_8244, aux_sym_10718⟩⟩ ⟨Y, aux_sym_8407⟩ _ aux_sym_1654 q ⟨aux_sym_5404 aux_sym_1323, aux_sym_1492⟩
    rw [mul_inv_cancel_left] at aux_sym_712
    have cl := (hs.sub _ (hs.least p m).1.1).1.1
    have e1 : D.aux_sym_251 (aux_sym_47 γ.1 q) = aux_sym_47 γ.1 '' D.aux_sym_251 p := by
      rw [((aux_sym_7230 r 𝔲 D V hV q aux_sym_1323.1).2 γ g1).2.1, ((aux_sym_7230 r 𝔲 D V hV p m).1 q aux_sym_1323.1 ((D.sep p m q aux_sym_1323.1).2 (aux_mem_lem_2483 _ aux_sym_1323))).1]
    obtain ⟨h_step_11544, d1, d2⟩ := aux_sym_1524 𝔥 _ N a3 aux_sym_6438
    obtain ⟨δ, d3, -, aux_sym_5663⟩ := (l.fld_172 g₁ r₁ g r).2.1 γ₁ γ r1 g1
    obtain ⟨h_step_36609, aux_sym_6133⟩ := aux_exists_lem_379 G δ h_step_11544
    have aux_sym_7310 := (d2 s hs' q aux_sym_1323.1).2 ⟨p, ((l.fld_256 g r _ p n1).2.1 q aux_sym_1323).2.1.ge (aux_mem_lem_1481 _ m), a3⟩
    refine ⟨((⟨γ', Finset.mem_filter.2 ⟨aux_sym_8244, aux_sym_10718⟩⟩, ⟨Y, aux_sym_8407⟩), ⟨_, (hB (aux_sym_13 h_step_36609) (aux_sym_2836 (aux_sym_47 γ₁.1 s) (aux_sym_47 γ.1 q))).1⟩,
      ⟨_, (hB (aux_sym_13 h_step_36609) (aux_sym_2836 (aux_sym_47 γ₁.1 s) (aux_sym_47 γ.1 q))).2⟩), _, aux_sym_4651, aux_sym_9160, ?_⟩
    rw [aux_sym_421, e1]
    refine ⟨aux_sym_712.1, g2, ⟨⟨_, aux_lem_14402 hV a1 aux_sym_4651 aux_sym_9160, aux_sym_421⟩, aux_sym_712.2⟩, (eq_of_finset_lem_261 G b hg D g1 cl).2.2.trans a2, h_step_36609,
      aux_sym_5663 s hs' q aux_sym_1323.1 ▸ ((aux_lem_4573 G l d3 aux_sym_6133).2.2 _ aux_sym_7310.1).2.1 aux_sym_7310, aux_lem_21235 ((aux_lem_4573 G l d3 aux_sym_6133).1 _ d1) (by nlinarith), rfl, rfl,
      fun T hT h => ?_⟩
    have f1 := aux_sym_9938 G l (aux_lem_7420 l g1) hT
    have f2 := aux_sym_3653 G l (aux_lem_7420 l g1) hT
    rw [inv_inv] at f2
    have aux_sym_2616 := ((aux_lem_4573 G l (aux_lem_7420 l d3) (aux_lem_2776 δ aux_sym_6133)).2.2 _ h.1).2.1 h
    rw [← f2, ← aux_sym_5663 s hs' _ f1, aux_sym_3653 G l d3 (((l.fld_172 g₁ r₁ g r).1 _ _).1.2 ⟨hs', f1⟩)] at aux_sym_2616
    obtain ⟨T', aux_sym_9157, aux_sym_3991⟩ := (d2 s hs' _ f1).1 aux_sym_2616
    exact ⟨_, aux_lem_14402 cl (aux_sym_6135 T' aux_sym_9157.1 aux_sym_3991) f1 (aux_lem_7253 ((D.sep _ f1 _ aux_sym_9157.1).2 (aux_mem_lem_2483 _ aux_sym_9157))), f2⟩) h3
  choose! q aux_sym_1323 aux_sym_1492 aux_sym_4257 aux_sym_9620 using t2
  obtain ⟨T, u1, aux_sym_8753, aux_sym_10939, u4, h_step_45198⟩ := hC x _ r2 n _ (S'.image fun p => aux_sym_47 x.1.1.1.1 (q p)) (Nat.mul_pos (by omega) aux_sym_10678)
    (Finset.forall_mem_image.2 aux_sym_9620) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => h2 p (t1 hp) p' (t1 hp') (by
        obtain ⟨a, a0, a1⟩ := aux_sym_1492 p hp
        obtain ⟨a', a2, a3⟩ := aux_lem_7253 (aux_sym_1492 p' hp')
        rw [← aux_sym_3653 G l (h_step_20903 x.1.1) (aux_sym_1323 p' hp'), ← show _ = aux_sym_47 _ (q p') from e, aux_sym_3653 G l (h_step_20903 x.1.1) (aux_sym_1323 p hp), a1,
          smul_smul] at a3
        exact ⟨_, mul_ne_zero a2 a0, a3⟩)])
  obtain ⟨p, hp, e⟩ := Finset.mem_image.1 u1
  exact ⟨p, t1 hp, ((aux_sym_7230 r 𝔲 D V hV p (aux_sym_4359 hV (h1 p (t1 hp)).1)).1 _ (aux_sym_1323 p hp) (aux_sym_1492 p hp)).2 (((aux_sym_7230 r 𝔲 D V hV _ (aux_sym_1323 p hp)).2
    _ (h_step_20903 x.1.1)).2.2 (e ▸ ju r 𝔲 D _ _ T (eq_of_finset_lem_261 G b hg D (h_step_20903 x.1.1) hV).1 aux_sym_8753 (e ▸ aux_sym_4257 p hp) aux_sym_10939 u4 h_step_45198))⟩
end aux_sym_2832
