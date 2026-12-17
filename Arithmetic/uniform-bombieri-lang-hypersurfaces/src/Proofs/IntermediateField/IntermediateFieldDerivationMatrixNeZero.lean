import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly30
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe12
import Proofs.IntermediateField.IntermediateFieldDerivationMatrixIff4
import Proofs.Computability.Computable7
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs776
open IntermediateField GT AuxNs5267.aux_sym_2504.J Set Module aux_sym_9017 aux_sym_9017.AuxNs1228
open Fintype (card)
open AuxNs5946 (aux_sym_7787)
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n l : ℕ}
theorem derivation_ne_zero_lem (h : AuxNs34 k K l) (e : Algebra.trdeg k K = n) : ∃ (z : Fin n → K) (D : Fin n → Derivation k K K), AuxStruct153 z D ∧ ∃ u ≠ 0, AuxStruct77 D l (fun O => (ht z O)⁻¹) u := by
  obtain ⟨σ, _, _, z, D, f, u, u0, hu⟩ := h
  have hc : card σ = n := by
    have := f.tb.cardinalMk_eq_trdeg
    rw [e, Cardinal.mk_fintype] at this
    exact_mod_cast this
  obtain ⟨ε⟩ : Nonempty (Fin n ≃ σ) := ⟨(Fintype.equivFinOfCardEq hc).symm⟩
  refine ⟨z ∘ ε, D ∘ ε, AuxNs3441.aux_lem_8884 f ε, u, u0, fun O o => ?_⟩
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := (hu O o).mono (inv_anti₀ (aux_lt_lem_574 (z ∘ ε) O) (aux_lem_31587 (range_comp_subset_range ε z)))
  exact ⟨w ∘ ε, fun i => aux_sym_3055 _, by rwa [AuxNs3441.eq_of_derivation_lem_741]⟩
theorem aux_sym_2927 {ι : Type} [Fintype ι] {D : Fin n → Derivation k K K} {x : ι → K} {c : K} (a : c ∈ aux_sym_4644 D l) (b : ∀ i, c * x i ∈ aux_sym_4644 D l) : AuxStruct77 D l (fun O => (ht x O)⁻¹) c := fun O o => by
  obtain ⟨β, m, h_step_31829, e⟩ := aux_ne_zero_lem_662 x O
  have h : c * β ∈ aux_sym_4644 D l := by
    rcases m with rfl | ⟨i, rfl⟩
    · rwa [mul_one]
    · exact b i
  have := (aux_iff_lem_279.1 h O o).smul (g' := β⁻¹) (γ' := (ht x O)⁻¹) (by rw [mul_one, map_inv₀, e])
  rwa [mul_comm c, inv_mul_cancel_left₀ h_step_31829] at this
theorem aux_sym_8571 (aux_sym_5256 : aux_sym_9017.auxDef_2537) [CharZero k] [Algebra aux_sym_7787 k] (q : AuxNs15 aux_sym_7787 k) (aux_sym_7933 : 0 < l) (h : AuxNs34 k K l) (e : Algebra.trdeg k K = n) : ∃ (x : Fin (n + 1) → K) (D : Fin n → Derivation k K K) (c : K) (L : ℕ),
    AuxStruct153 (x ∘ Fin.succ) D ∧ adjoin k (range x) = ⊤ ∧ c ≠ 0 ∧ c ∈ aux_sym_4644 D L ∧ (∀ i, c * x i ∈ aux_sym_4644 D L) ∧ l ≤ L ∧ L ≤ (n + 3) * l := by
  obtain ⟨z, D, f, u, u0, hu⟩ := derivation_ne_zero_lem h e
  have := f.fin
  obtain ⟨r, hr, s, hs, s0, top⟩ := aux_sym_168 _ (aux_sym_5256 k K f.fg _ z D f q l u u0 hu)
  rw [Fintype.card_fin] at hr hs
  have a : u ∈ aux_sym_4644 D l := aux_iff_lem_279.2 fun O o => (hu O o).mono (inv_le_one_of_one_le₀ (aux_le_lem_338 _ _))
  have b : ∀ i, z i * u ∈ aux_sym_4644 D l := fun i => aux_iff_lem_279.2 fun O o => (hu O o).smul (mul_inv_le_one_of_le₀ (aux_le_lem_7029 _ _ i) (aux_lt_lem_574 _ _).le)
  refine ⟨Fin.cons (r / s) z, D, u * s, _, f, ?_, mul_ne_zero u0 s0, aux_sym_964 a hs, fun i => ?_, Nat.le_add_right _ _, by nlinarith⟩
  · rw [Fin.range_cons, ← union_singleton, ← adjoin_adjoin_left, top]
    rfl
  · refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero, mul_assoc u, mul_div_cancel₀ _ s0]
      exact aux_sym_964 a hr
    · rw [Fin.cons_succ, mul_comm (u * s), ← mul_assoc]
      exact aux_sym_964 (b _) hs
theorem aux_lem_33472 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_8551 : aux_sym_9017.auxDef_13503) (aux_sym_5256 : aux_sym_9017.auxDef_2537) : AuxNs2186.auxDef_995 := by
  rintro ⟨C, aux_sym_6769, hC⟩ ⟨B, aux_sym_519, hB⟩
  obtain ⟨F, cF, hF⟩ := aux_sym_2745 aux_sym_6769 aux_sym_519
  refine ⟨F, cF, fun n m m0 ih => ⟨(hF n m).1, fun k K _ _ _ _ _ q g e gt => ?_⟩⟩
  obtain ⟨pos, s, aux_sym_1793, aux_sym_7758, aux_sym_4711, aux_sym_3308⟩ := hF n m
  have ex : ∃ l, 0 < l ∧ AuxNs34 k K l := by
    obtain ⟨fg, n, z, -, -, -, tb, -⟩ := id gt
    obtain ⟨D, f, -⟩ := (aux_sym_7649 k K fg _ z tb).1
    obtain ⟨i, i0, ne, ge⟩ := (aux_sym_8551 k K fg _ z D f 0).2.2.2.2.2 gt
    exact ⟨i, i0, (aux_sym_8551 k K fg _ z D f i).2.2.2.1.2 ⟨ne, ⟨fun x => isAlgebraic_algebraMap (⟨x, Eq.ge ge IntermediateField.mem_top⟩ : adjoin k _)⟩⟩⟩
  obtain ⟨l, ⟨aux_sym_7933, lv⟩, aux_sym_6281⟩ : ∃ l, (0 < l ∧ AuxNs34 k K l) ∧ ∀ l', 0 < l' ∧ AuxNs34 k K l' → l ≤ l' := by
    classical exact ⟨_, Nat.find_spec ex, fun _ => Nat.find_min' ex⟩
  rcases n.eq_zero_or_pos with rfl | n0
  · obtain ⟨z, D, f, u, u0, hu⟩ := derivation_ne_zero_lem lv e
    refine ⟨_, inferInstance, inferInstance, z, D, f, u, u0, fun O o => (hu O o).imp fun w h => ⟨h.1, ?_⟩⟩
    have j : aux_sym_7980 D w = 1 := Matrix.det_isEmpty
    have := h.2
    rwa [j, map_one, one_pow] at this ⊢
  refine aux_lem_19916 aux_sym_8551 lv (aux_sym_3308 l aux_sym_7933 ?_) pos
  obtain ⟨x, D, c, L, f, top, c0, hc, hx, lL, Ll⟩ := aux_sym_8571 aux_sym_5256 q aux_sym_7933 lv e
  obtain ⟨μ, aux_sym_3731, m1, aux_sym_1112⟩ := low (C := C n m) Ll
  have t0 : 0 < 2 * (C n m + 1) * (n + 3) := by positivity
  generalize 2 * (C n m + 1) * (n + 3) = t at aux_sym_7758 aux_sym_4711 m1 t0
  by_cases v : ∀ b > 0, finrank k (aux_sym_4644 D (L * b)) ≤ (t * b) ^ n
  · refine .inr (lL.trans (hB s k q K g n aux_sym_1793 x D L c n0 f top ?_ ⟨aux_sym_7933.trans_le lL, c0, aux_sym_2927 hc hx, fun b aux_sym_3389 => ?_⟩ False.elim))
    · rcases aux_sym_4293 x _ _ (aux_sym_8551 k K f.fg _ _ D f _).1 ((t * (n + 1)) ^ n) c c0 hc hx (aux_sym_10847 _ _) with p | ⟨P, P0, d, p⟩
      · rw [Fintype.card_fin, mul_comm _ L] at p
        exact absurd (p.trans (v _ (by positivity))) (aux_sym_7269 t n).not_ge
      · rw [Fintype.card_fin] at d
        exact ⟨P, P0, d.trans aux_sym_4711, p⟩
    · rw [Fintype.card_fin]
      exact (v b aux_sym_3389).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right b aux_sym_7758) n)
  · push Not at v
    obtain ⟨b, aux_sym_3389, v⟩ := v
    obtain ⟨l', p0, p1, p2⟩ := hC n m m0 ih k K f.fg _ _ D f q g gt (Fintype.card_fin n) μ aux_sym_3731 _ _ (Nat.mul_pos t0 aux_sym_3389) (m1 b) v
    exact .inl (aux_sym_1112 ((aux_sym_6281 l' ⟨p0, p2⟩).trans p1))
end AuxNs2186.AuxNs776
