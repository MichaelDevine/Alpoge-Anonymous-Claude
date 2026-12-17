import Proofs.General.AuxDefs4
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq14
import Proofs.MvPolynomial.MvpolyMatrixIdealEq3

set_option autoImplicit false

noncomputable section

open MvPolynomial aux_sym_4033
open Filter hiding map

namespace aux_sym_7646

theorem aux_lem_15912 : AuxStruct3 → auxDef_8173 → auxDef_4847 → derivationMatrixDetDef_2 → localRingRingHomEvalDef → intermediateFieldDef_32 → auxDef_9781 := by
  intro o aux_sym_7584 co cc aux_sym_10152 aux_sym_4713 k E L J _ _ _ _ _ _ _ _ _ N n d a b e r m p κ τ δ y A G G₀ γ γ₀ l₀ S₀ x D ω ha hb _ hG hγ hom can g
  classical
  haveI : CharZero k := (algebraMap k ℂ).charZero
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have aux_sym_10497 : AuxNs3658 n a b e (gen G) γ := by
    have := ((o.sat N A (gen G₀)).2.2.2.2.2.2 E (A.val : A →+* E)).2.2.1 n a b e γ₀ can
    rw [← ((o.gen N A J G₀).2.2.2 E _).1, hG] at this
    have e : γ = fun l S => map (A.val : A →+* E) (γ₀ l S) := _root_.funext fun l => _root_.funext fun S => (hγ l S).symm
    rw [e]
    exact this
  have kill : ∀ u c, D (.inr u) (algebraMap E L c) = 0 := fun u c => by
    rw [((o.aux_sym_7306 k L).2.2 E).2 p τ δ hb.basis hb.dual]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : D (.inr u) (algebraMap E L (τ i)) = 0 := (g.dual (.inr u) (.inl i)).trans (if_neg Sum.inr_ne_inl)
    rw [this, mul_zero]
  have dual : ∀ u v : Fin r × Fin n, D (.inr u) (x v.1 (S₀ v.2)) = if u = v then 1 else 0 := fun u v =>
    (g.dual (.inr u) (.inr v)).trans (if_congr Sum.inr_injective.eq_iff rfl rfl)
  have ch := fun i => cc N n a b e d k E L J (algebraMap E L) G γ l₀ S₀ (x i) (fun j => D (.inr (i, j))) hom aux_sym_10497
    (g.on i).1 (g.on i).2 (fun j c => kill _ c) fun j j' => (dual (i, j) (i, j')).trans (if_congr (by simp) rfl rfl)
  have off : ∀ (u : Fin r × Fin n) i j, u.1 ≠ i → D (.inr u) (x i j) = 0 := fun u i j h =>
    (ch i).2.1 _ (kill u) (fun j' => (dual u (i, j')).trans (if_neg fun q => h (congrArg Prod.fst q))) j
  obtain ⟨N', z, hz⟩ := aux_sym_4713 N r E L x g.fg fun i => (g.on i).1.1
  have tr : Algebra.trdeg E L = (r * n : ℕ) := by
    rw [← g.basis.cardinalMk_eq_trdeg]
    simp
  obtain ⟨d', q', G', aux_sym_425, aux_sym_10007⟩ := co N' (r * n) E L z tr fun c => ⟨(hz c).1, (hz c).2.1, (hz c).2.2.1⟩
  choose l h_step_17229 hl using fun c => (hz c).2.2.2
  choose e₀ AuxStruct153 hF hχ using fun c => IntermediateFieldMvpolyNs26.aux_sym_6199 (gen G') z (fun f k h => (aux_sym_10007.2 f k h).2) c (hz c).1 (auxDef_7722 E z c) rfl
  obtain ⟨x', hx'⟩ : ∃ x' : Fin (N' + 1) → Fin r → Fin N → L, ∀ c i, x' c i = (x i (l c i))⁻¹ • x i := ⟨_, fun _ _ => rfl⟩
  have aux_sym_4502 : ∀ c i j, x' c i j = x i j / x i (l c i) := fun c i j => by
    rw [hx', Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have x1 : ∀ c i, x' c i (l c i) = 1 := fun c i => (aux_sym_4502 _ _ _).trans (div_self (h_step_17229 c i))
  have aux_sym_4537 : ∀ c i j, x' c i j ∈ auxDef_7722 E z c := fun c i j => (aux_sym_4502 c i j).symm ▸ hl c i j
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ∀ c, Fin r → Fin N → auxDef_7722 E z c, ∀ c i, (fun j => (ξ c i j : L)) = x' c i :=
    ⟨fun c i j => ⟨_, aux_sym_4537 c i j⟩, fun _ _ => rfl⟩
  have h_step_3229 : ∀ c i (f : aux_sym_123 N E), ((aeval (ξ c i) f : auxDef_7722 E z c) : L) = aeval (x' c i) f := fun c i f => by
    rw [IntermediateFieldMvpolyNs26.aeval_eq_lem_38, hξ]
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Fin (N' + 1) → (Fin r → Fin n → Fin N) → L, ∀ c S,
    Γ c S = ∏ i, aeval (x' c i) (aux_sym_9676 γ (l c i) (S i)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Fin (N' + 1) → (Fin r → Fin n → Fin N) → L, ∀ c S,
    Δ c S = (Matrix.of fun u v : Fin r × Fin n => D (.inr u) (x' c v.1 (S v.1 v.2))).det := ⟨_, fun _ _ => rfl⟩
  have key : ∀ c S, Γ c S = (∏ i, aeval (x i) (aux_sym_9676 γ l₀ S₀) / x i (l c i) ^ b) * Δ c S ^ a := fun c S => by
    rw [hΓ, hΔ, IntermediateFieldMvpolyNs26.aux_sym_55 _ fun u v h => by
      rw [Matrix.of_apply, aux_sym_4502, Derivation.leibniz_div, off u _ _ h, off u _ _ h, smul_zero, smul_zero, sub_zero, smul_zero],
      ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h := (ch i).2.2 (l c i) (S i) (h_step_17229 c i)
    rw [← hx', ← aeval_def, ← aeval_def] at h
    rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (h_step_17229 c i)), h]
    simp only [Matrix.of_apply, aux_sym_4502]
  have h_step_1397 : ∀ c S, Γ c S ≠ 0 → Δ c S ≠ 0 := fun c S h q => h (by rw [key, q, zero_pow ha.ne', mul_zero])
  have aux_sym_5719 : ∀ c S, Γ c S ≠ 0 → (ω / Δ c S) ^ a * Γ c S = ω ^ a * ∏ i, aeval (x i) (aux_sym_9676 γ l₀ S₀) / x i (l c i) ^ b :=
    fun c S h => by
      rw [key c S, div_pow, mul_comm _ (Δ c S ^ a), ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (h_step_1397 c S h))]
  have h_step_39453 : ∀ c S, Γ c S ∈ auxDef_7722 E z c := fun c S => by
    rw [hΓ]
    exact prod_mem fun i _ => h_step_3229 c i _ ▸ Subtype.prop _
  have mU : ∀ c S, Γ c S ≠ 0 → ω / Δ c S * Γ c S ∈ auxDef_7722 E z c := fun c S h => by
    haveI := (hz c).2.1
    haveI := (hz c).2.2.1
    haveI := aux_sym_7584 E (auxDef_7722 E z c)
    refine IntermediateFieldMvpolyNs26.aux_mem_lem_773 _ ha fun O hO => ?_
    rw [mul_pow, ← mul_pow_sub_one ha.ne' (Γ c S), ← mul_assoc, aux_sym_5719 c S h]
    refine mul_mem (g.int O (l c) (fun s => ?_) (fun i => hO _ (algebraMap_mem _ _)) fun i => ⟨h_step_17229 c i, fun j => hO _ (hl c i j)⟩)
      (pow_mem (hO _ (h_step_39453 c S)) _)
    rw [IsScalarTower.algebraMap_apply k E L]
    exact hO _ (algebraMap_mem _ _)
  obtain ⟨q, c, S, ne, all⟩ := IntermediateFieldMvpolyNs26.aux_decl_376 fun c S => Γ c S ≠ 0
  obtain ⟨e', e0, he⟩ : ∃ e' : ℕ, 0 < e' ∧ ∀ β, e₀ (c β) (Γ (c β) (S β)) ≤ e' ∧ e₀ (c β) (ω / Δ (c β) (S β) * Γ (c β) (S β)) ≤ e' ∧
      ∀ i j, e₀ (c β) (x' (c β) i j * Γ (c β) (S β)) ≤ e' :=
    ((eventually_gt_atTop 0).and (eventually_all.2 fun β => (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      (eventually_all.2 fun i => eventually_all.2 fun j => eventually_ge_atTop _)))).exists
  obtain ⟨P, aux_sym_3475, aux_sym_2591, h_step_16880⟩ : ∃ P : AuxNs4935 ⟨N, n, d, N' + 1, d', r, q, e', fun β => l (c β), S⟩ E,
      (∀ β : Fin q, P.h β = AuxStruct153 (c β) (Γ (c β) (S β)) e') ∧ (∀ β : Fin q, P.u β = AuxStruct153 (c β) (ω / Δ (c β) (S β) * Γ (c β) (S β)) e') ∧
        ∀ (β : Fin q) (i : Fin r) (j : Fin N), P.ψ β i j = AuxStruct153 (c β) (x' (c β) i j * Γ (c β) (S β)) e' :=
    ⟨⟨_, _, _⟩, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  have hh : ∀ β : Fin q, (P.h β).IsHomogeneous e' ∧ aeval z (P.h β) = z (c β) ^ e' * Γ (c β) (S β) := fun β =>
    (aux_sym_3475 β).symm ▸ hF _ _ (h_step_39453 _ _) e' (he β).1
  have hu : ∀ β : Fin q, (P.u β).IsHomogeneous e' ∧ aeval z (P.u β) = z (c β) ^ e' * (ω / Δ (c β) (S β) * Γ (c β) (S β)) := fun β =>
    (aux_sym_2591 β).symm ▸ hF _ _ (mU _ _ (ne β)) e' (he β).2.1
  have hψ : ∀ (β : Fin q) (i : Fin r) (j : Fin N), (P.ψ β i j).IsHomogeneous e' ∧
      aeval z (P.ψ β i j) = z (c β) ^ e' * (x' (c β) i j * Γ (c β) (S β)) := fun β i j =>
    (h_step_16880 β i j).symm ▸ hF _ _ (mul_mem (aux_sym_4537 _ i j) (h_step_39453 _ _)) e' ((he β).2.2 i j)
  have h0 : ∀ β : Fin q, z (c β) ^ e' * Γ (c β) (S β) ≠ 0 := fun β => mul_ne_zero (pow_ne_zero _ (hz _).1) (ne β)
  have pt : ∀ (β : Fin q) (i : Fin r), P.aux_sym_283 (algebraMap E L) β z i = x' (c β) i := fun β i => _root_.funext fun j => by
    change aeval z (P.ψ β i j) / aeval z (P.h β) = _
    rw [(hψ β i j).2, (hh β).2, mul_left_comm, mul_div_cancel_right₀ _ (h0 β)]
  have aux_sym_10745 : ∀ β : Fin q, aeval z (P.u β) / aeval z (P.h β) = ω / Δ (c β) (S β) := fun β => by
    rw [(hu β).2, (hh β).2, mul_left_comm, mul_div_cancel_right₀ _ (h0 β)]
  haveI := (hz 0).2.1
  refine ⟨N' + 1, d', q, e', q', fun β => l (c β), S, G', P, z, aux_sym_425, aux_sym_10007, IntermediateFieldMvpolyNs26.top z 0 (auxDef_7722 E z 0) rfl, e0,
    fun β => ⟨(hh β).1, (hu β).1, fun i => ⟨?_, fun j => (hψ β i j).1⟩⟩, fun K _ φ w hw => ?_,
    fun β => ⟨(hh β).2.trans_ne (h0 β), fun i => (pt β i).trans (hx' _ _), ?_, ?_⟩⟩
  · refine (h_step_16880 β i (l (c β) i)).trans (Eq.trans ?_ (aux_sym_3475 β).symm)
    rw [x1, one_mul]
  · obtain ⟨c', hc'⟩ : ∃ c' : Fin (N' + 1), w c' ≠ 0 := Function.ne_iff.1 hw.1
    obtain ⟨χ, h_step_41719, h_step_26876⟩ := hχ c' K φ w hw hc'
    have ev : ∀ i (f : aux_sym_123 N E), χ (aeval (ξ c' i) f) = eval₂ φ (fun j => χ (ξ c' i j)) f := fun i f => by
      rw [aeval_def, eval₂_comp_left, show χ.comp (algebraMap E _) = φ from RingHom.ext h_step_41719]
      rfl
    have one : ∀ i, χ (ξ c' i (l c' i)) = 1 := fun i => by
      rw [show ξ c' i (l c' i) = 1 from Subtype.ext ((congrFun (hξ c' i) _).trans (x1 c' i)), map_one]
    have zero : ∀ i j, eval₂ φ (fun j => χ (ξ c' i j)) (G j) = 0 := fun i j => by
      have : aeval (x' c' i) (G j) = 0 := by
        rw [hx', aeval_def, aux_sym_7646.AuxNs81.aux_sym_5205 _ _ _ (hom j), (g.on i).1.2 _ (Ideal.subset_span ⟨j, rfl⟩), mul_zero]
      rw [← ev, show aeval (ξ c' i) (G j) = 0 from Subtype.ext ((h_step_3229 c' i _).trans this), map_zero]
    choose S' _ _ hS' _ using fun i => aux_sym_10152 N n a b e d E K J φ G γ (l c' i) (fun j => χ (ξ c' i j)) hom aux_sym_10497 (one i) (zero i)
    have h_step_42444 : χ ⟨Γ c' S', h_step_39453 c' S'⟩ ≠ 0 := by
      have : (⟨Γ c' S', h_step_39453 c' S'⟩ : auxDef_7722 E z c') = ∏ i, aeval (ξ c' i) (aux_sym_9676 γ (l c' i) (S' i)) := Subtype.ext (by
        refine (hΓ c' S').trans (Eq.trans ?_ (map_prod (auxDef_7722 E z c').val _ _).symm)
        exact Finset.prod_congr rfl fun i _ => (h_step_3229 c' i _).symm)
      rw [this, map_prod]
      exact Finset.prod_ne_zero_iff.2 fun i _ => (ev i _).trans_ne (hS' i).ne_zero
    obtain ⟨β, rfl, rfl⟩ := all c' S' fun h => h_step_42444 (by rw [show (⟨Γ c' S', h_step_39453 c' S'⟩ : auxDef_7722 E z c') = 0 from Subtype.ext h, map_zero])
    exact ⟨β, ((congrArg (eval₂ φ w) (aux_sym_3475 β)).trans (h_step_26876 ⟨_, h_step_39453 _ _⟩ e' (he β).1)).trans_ne (mul_ne_zero (pow_ne_zero _ hc') h_step_42444)⟩
  · refine Eq.trans ?_ (div_mul_cancel₀ ω (h_step_1397 _ _ (ne β)))
    refine congrArg₂ (· * ·) (aux_sym_10745 β) (Eq.trans (congrArg Matrix.det (Matrix.ext fun u v => ?_)) (hΔ (c β) (S β)).symm)
    exact congrArg (D (.inr u)) (congrFun (pt β v.1) _)
  · refine Eq.trans ?_ (aux_sym_5719 _ _ (ne β))
    refine congrArg₂ (· * ·) (congrArg (· ^ a) (aux_sym_10745 β)) (Eq.trans ?_ (hΓ (c β) (S β)).symm)
    exact Finset.prod_congr rfl fun i _ => congrArg (fun t => aeval t (aux_sym_9676 γ (l (c β) i) (S β i))) (pt β i)

end aux_sym_7646
