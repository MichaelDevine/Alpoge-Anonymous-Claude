import Proofs.MvPolynomial.MvpolyRingHomSubring2
import Proofs.Derivation.DerivationMvpolyIdeal5
import Proofs.General.AuxLemmas242

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.aux_sym_3900
open aux_sym_9078.aux_sym_3096 aux_sym_6671.N
variable {σ K L : Type} [Field K] [Field L] [CharZero L] [IsAlgClosed L] [Fintype σ] {n : ℕ} {T : σ → L}
  {W : ValuationSubring ℂ} {q : aux_decl_700 T →+* ℂ} {V : ValuationSubring L}

theorem aux_sym_158 (hT : IsTranscendenceBasis ℚ T) (hq : ∀ b, q b ∈ W ∧ b.1 ∈ V ∧ (V.valuation b < 1 ↔ W.valuation (q b) < 1))
    {α β : L} (ha : α ∈ aux_decl_700 T) (hb : β ∈ aux_decl_700 T) (aux_sym_3389 : W.valuation (val q β) ≠ 0)
    (h : ∀ O, aux_sym_4578 (aux_sym_1037 T) V O → O.valuation α ≤ O.valuation β) : W.valuation (val q α) ≤ W.valuation (val q β) ∧
      (W.valuation (val q α) = W.valuation (val q β) → ∀ O, aux_sym_4578 (aux_sym_1037 T) V O → O.valuation α = O.valuation β) := by
  have := hT.isAlgebraic_field
  have h_step_31829 : β ≠ 0 := fun e => aux_sym_3389 (by rw [e, aux_sym_290, map_zero])
  obtain ⟨w, aux_sym_7635, aux_sym_3055, aux_sym_4725⟩ := aux_sym_9145 (aux_lem_1971 hT.1) (aux_sym_8037 V fun i => (hq ⟨_, aux_mem_lem_689 T i⟩).2.1) (f := α / β) fun O t =>
    O.mem_of_valuation_le_one _ (map_div₀ O.valuation α β ▸ div_le_one_of_le₀ (h O t) zero_le)
  have a1 := aux_iff_lem_1957.2 aux_sym_7635
  have a2 := aux_iff_lem_1957.2 aux_sym_4725
  have e : w * α = w * (α / β) * β := by field_simp
  have e' := congrArg (fun b => W.valuation (val q b)) e
  simp only [aux_lem_585 q a1 ha, aux_lem_585 q a2 hb, map_mul] at e'
  rw [aux_lem_9595 q a1, (aux_lem_474 (hq _).1).eq_or_lt.resolve_right fun l => ((hq ⟨w, a1⟩).2.2.2 l).ne aux_sym_3055, one_mul, aux_lem_9595 q a2] at e'
  refine ⟨e'.trans_le (mul_le_of_le_one_left' (aux_lem_474 (hq _).1)), fun p O t => ?_⟩
  have := congrArg O.valuation e
  rwa [map_mul, map_mul, (aux_lem_474 (aux_sym_4578.aux_decl_318 t a1)).eq_or_lt.resolve_right fun l => (t.2 _ aux_sym_7635 l).ne aux_sym_3055,
    (aux_lem_474 (aux_sym_4578.aux_decl_318 t a2)).eq_or_lt.resolve_right fun l => ((hq ⟨_, a2⟩).2.2.1 (t.2 _ aux_sym_4725 l)).ne
      (mul_right_cancel₀ aux_sym_3389 (by rw [← e', p, one_mul])), one_mul, one_mul] at this

theorem aux_sym_822 (aux_sym_8147 : auxDef_9151) (fac : auxDef_10665) {j : K →+* L} {Ψ : Finset K} {N e A E : ℕ} {a : K → ℕ} {t : Fin n → K} {i₀ : σ} {f : Fin n → σ}
    (hT : IsTranscendenceBasis ℚ T) (e0 : 0 < e) (aux_sym_5432 : 0 < E) (hΨ : ∀ ψ ∈ Ψ, N * ψ ∈ aux_decl_700 t)
    (he : ∀ ι : L ≃+* L, (∀ i, ι (j (t i)) = j (t i)) → ∀ ψ ∈ Ψ, (ι ^ e) (j ψ) = j ψ)
    (hf : ∀ i, f i ≠ i₀ ∧ j (t i) = T i₀ ^ (e * E * a (t i)) * T (f i))
    (hq : ∀ b, q b ∈ W ∧ b.1 ∈ V ∧ (V.valuation b < 1 ↔ W.valuation (q b) < 1)) (q0 : val q (T i₀) ≠ 0)
    (aux_sym_1323 : W.valuation (val q (T i₀)) < 1) (hN : W.valuation ((N * (e * E * A).factorial : ℕ) : ℂ) = 1)
    (ha : ∀ ψ ∈ Ψ, a ψ ≤ A ∧ W.valuation (val q (N * j ψ)) = W.valuation (val q (T i₀)) ^ (e * E * a ψ)) :
    AuxStruct232 j {O | aux_sym_4578 (aux_sym_1037 T) V O} (T i₀ ^ (e * E)) A N a t Ψ := by
  have := hT.isAlgebraic_field
  have : Nonempty σ := ⟨i₀⟩
  have aux_sym_3795 := aux_mem_lem_689 T i₀
  have p0 : 0 < W.valuation (val q (T i₀)) := zero_lt_iff.2 (W.valuation.ne_zero_iff.2 q0)
  have pl := fun a b : ℕ => pow_le_pow_iff_right_of_lt_one₀ (m := a) (n := b) p0 aux_sym_1323
  have az : ∀ ψ ∈ Ψ, N * j ψ ∈ aux_decl_700 T := fun ψ m => aux_iff_lem_131.2 fun O o => by
    have := aux_iff_lem_131.1 (hΨ ψ m) (O.comap j) fun i => show j _ ∈ O from (hf i).2 ▸ mul_mem (pow_mem (o _) _) (o _)
    rwa [ValuationSubring.mem_comap, map_mul, map_natCast] at this
  rw [Nat.cast_mul, map_mul] at hN
  have aux_sym_7789 : ∀ m : ℕ, W.valuation m = 1 → V.valuation m = 1 := fun m h => (le_of_valuation_lem_427 _ m).eq_or_lt.resolve_right fun l =>
    ((hq m).2.2.1 l).ne (by rwa [map_natCast])
  have n1 : ∀ O, aux_sym_4578 (aux_sym_1037 T) V O → O.valuation N = 1 := fun O t => (le_of_valuation_lem_427 _ N).eq_or_lt.resolve_right fun l =>
    (t.2 _ (aux_iff_lem_1957.1 (natCast_mem _ N)) l).ne (aux_sym_7789 N (aux_eq_lem_253 (le_of_valuation_lem_427 _ _) (le_of_valuation_lem_427 _ _) hN))
  have aux_sym_6544 : ∀ O, aux_sym_4578 (aux_sym_1037 T) V O → ∀ b, O.valuation (N * b) = O.valuation b := fun O t b => by rw [map_mul, n1 O t, one_mul]
  have aux_sym_9569 : ∀ (O : ValuationSubring L) c, O.valuation (T i₀ ^ (e * E)) ^ c = O.valuation (T i₀ ^ (e * E * c)) := fun O c => by
    rw [pow_mul _ (e * E), map_pow _ _ c]
  have qp : ∀ c, W.valuation (val q (T i₀ ^ c)) = W.valuation (val q (T i₀)) ^ c := fun c => by rw [aux_lem_531 q aux_sym_3795, map_pow]
  have u1 : ∀ ψ ∈ Ψ, (∀ O, aux_sym_4578 (aux_sym_1037 T) V O → O.valuation (j ψ) ≤ O.valuation (T i₀ ^ (e * E * a ψ))) →
      aux_sym_87 j {O | aux_sym_4578 (aux_sym_1037 T) V O} (T i₀ ^ (e * E)) (a ψ) ψ := fun ψ m h O t => by
    rw [aux_sym_9569, ← aux_sym_6544 O t]
    exact (aux_sym_158 hT hq (az ψ m) (pow_mem aux_sym_3795 _) (qp _ ▸ pow_ne_zero _ p0.ne') fun O t => (aux_sym_6544 O t _).trans_le (h O t)).2
      ((ha ψ m).2.trans (qp _).symm) O t
  have aux_sym_8753 : ∀ ψ ∈ Ψ, ∀ c, (∀ O, aux_sym_4578 (aux_sym_1037 T) V O → O.valuation (j ψ) = O.valuation (T i₀ ^ c)) →
      aux_sym_87 j {O | aux_sym_4578 (aux_sym_1037 T) V O} (T i₀ ^ (e * E)) (a ψ) ψ := fun ψ m c h => u1 ψ m fun O t => by
    have := (aux_sym_158 hT hq (pow_mem aux_sym_3795 c) (az ψ m) ((ha ψ m).2 ▸ pow_ne_zero _ p0.ne') fun O t => ((aux_sym_6544 O t _).trans (h O t)).ge).1
    rw [qp, (ha ψ m).2, pl] at this
    rw [h O t, map_pow, map_pow]
    exact pow_le_pow_of_le_one zero_le (aux_lem_474 (aux_sym_4578.aux_decl_318 t aux_sym_3795)) this
  refine ⟨fun O t => aux_lem_474 (aux_sym_4578.aux_decl_318 t (pow_mem aux_sym_3795 _)), fun O t => O.mem_of_valuation_le_one _ (by rw [map_inv₀, n1 O t, inv_one]),
    fun O t i => ?_, fun ψ m => (ha ψ m).1, fun ψ m h => u1 ψ m fun O t => aux_sym_9569 O _ ▸ h O t,
    fun ψ m c h => aux_sym_8753 ψ m _ fun O t => (h O t).trans (aux_sym_9569 O c), fun ψ m ψ' m' d l => ?_, fun ψ m u h => ?_⟩
  · rw [aux_sym_9569, (hf i).2, map_mul]
    exact mul_le_of_le_one_right' (aux_lem_474 (aux_sym_4578.aux_decl_318 t (aux_mem_lem_689 T _)))
  · have := W.valuation.map_sub_le (ha ψ m).2.le ((ha ψ' m').2.trans_le ((pl _ _).2 (Nat.mul_le_mul_left _ l)))
    rw [← aux_lem_432 q (az ψ m) (az ψ' m'), ← mul_sub, ← map_sub, (ha _ d).2, pl] at this
    exact Nat.le_of_mul_le_mul_left this (mul_pos e0 aux_sym_5432)
  refine (fac σ L T hT i₀ V (j ψ) (e * E * A) (fun i => (hq ⟨_, aux_mem_lem_689 T i⟩).2.1)
    (fun z => pow_ne_zero _ p0.ne' (by rw [← (ha ψ m).2, z, mul_zero, aux_sym_290, map_zero]))
    (aux_sym_7789 _ (aux_eq_lem_253 (le_of_valuation_lem_427 _ _) (le_of_valuation_lem_427 _ _) ((mul_comm _ _).trans hN))) (fun O t => ⟨aux_lem_21016 (n1 O t) (aux_sym_4578.aux_decl_318 t (az ψ m)),
      fun g hg => ?_⟩) fun O t => O.mem_of_valuation_le_one _ (map_div₀ O.valuation _ _ ▸ div_le_one_of_le₀ (aux_sym_9569 O A ▸ h O t) zero_le)).elim
    fun c h => aux_sym_8753 ψ m c fun O t => (h.2 O t).trans (map_pow _ _ _).symm
  obtain z | l := (aux_lem_474 (aux_sym_4578.aux_decl_318 t aux_sym_3795)).eq_or_lt
  · obtain ⟨π, hπ, o⟩ := t.1
    exact u O t (by rw [map_pow, z, one_pow]) g.toRingEquiv (aux_lem_2888 (aux_lem_1971 hT.1) hπ o hg) fun i => show g _ = _ by
      rw [(hf i).2, map_mul, map_pow, eq_of_alg_hom_lem_170, eq_of_alg_hom_lem_170]
  · obtain ⟨κ, aux_sym_5336, aux_sym_5555, -, aux_sym_3657⟩ := aux_sym_8147 σ L T hT i₀ e O {j ψ} g.toRingEquiv e0 (aux_sym_4578.over t l) (eq_of_alg_hom_lem_170 g) fun b hb => hg b (aux_iff_lem_1957.1 hb)
    exact (aux_sym_3657 _ (Finset.mem_singleton_self _)).trans (he κ (fun i => by
      rw [(hf i).2, mul_assoc, pow_mul, map_mul, map_pow, aux_sym_5336, aux_sym_5555 _ (hf i).1]) ψ m)

theorem aux_lem_15489 : auxDef_8786 := by
  intro aux_sym_8147 fac sh n K _ _ _ x Φ hx hΦ
  classical
  obtain ⟨Ψ, B, N, sub, aux_sym_3759, hΨ, hB, H⟩ := aux_sym_1403 sh n x Φ hx hΦ
  obtain ⟨M, M0, hM⟩ := aux_sym_4795 ((Fintype.piFinset fun _ : Fin n => Ψ) ×ˢ (Ψ ∪ B)) Prod.fst Prod.snd
  choose! s _ hs using fun (t : Fin n → K) b (h : b ∈ aux_decl_700 t) => conj h
  have aux_sym_941 := mul_pos aux_sym_3759 M0
  refine ⟨Ψ, _, (((Fintype.piFinset fun _ : Fin n => Ψ) ×ˢ Ψ).sup fun p => (s p.1 ((N * M : ℕ) * p.2)).card).factorial, sub, aux_sym_941,
    Nat.factorial_pos _, hΨ, fun a => (H a).imp fun t aux_sym_8248 => ?_⟩
  have aux_sym_6480 : ∀ b ∈ aux_decl_700 x, b ∈ aux_sym_4464 t := fun b h => aux_iff_lem_386.2 fun O o r => aux_iff_lem_131.1 h O (aux_sym_8248.int O o (by simpa using r (N : ℚ)⁻¹))
  have mt := Fintype.mem_piFinset.2 aux_sym_8248.mem
  have az : ∀ b ∈ Ψ ∪ B, (N * M : ℕ) * b ∈ aux_decl_700 t := fun b h => by
    rw [Nat.cast_mul, mul_assoc]
    exact mul_mem (natCast_mem _ N) (hM (t, b) (Finset.mem_product.2 ⟨mt, h⟩)
      (aux_sym_6480 b ((Finset.mem_union.1 h).elim (fun h => (hΨ b h).2) (hB b))))
  have h_step_4365 := fun ψ m => az ψ (Finset.mem_union_left _ m)
  refine ⟨aux_lem_26436 hx fun i => aux_sym_6480 _ (aux_mem_lem_689 x i), aux_sym_8248.mem, h_step_4365, fun L _ _ _ j => ?_⟩
  have he : ∀ ι : L ≃+* L, (∀ i, ι (j (t i)) = j (t i)) → ∀ ψ ∈ Ψ, (ι ^ (((Fintype.piFinset fun _ : Fin n => Ψ) ×ˢ Ψ).sup
      fun p => (s p.1 ((N * M : ℕ) * p.2)).card).factorial) (j ψ) = j ψ := fun ι h ψ m => by
    have := aux_sym_5201 ((s t ((N * M : ℕ) * ψ)).image j) (fun i => Finset.mem_image.2 (hs t _ (h_step_4365 ψ m) L j (ι ^ i) fun k => aux_eq_lem_3237 (h k) i))
      (Finset.card_image_le.trans (Finset.le_sup (f := fun p : (Fin n → K) × K => (s p.1 ((N * M : ℕ) * p.2)).card)
        (b := (t, ψ)) (Finset.mem_product.2 ⟨mt, m⟩)))
    rw [map_mul j, map_natCast j, map_mul, map_natCast] at this
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 aux_sym_941.ne') this
  refine ⟨fun ι h => ⟨he ι h, (aux_sym_8248.aux_sym_9828 L j ι h).imp And.left fun ⟨ψ, m, ψ', m', b, hb, e⟩ => ⟨ψ, m, ψ', m', _,
    az b (Finset.mem_union_right _ hb), by rw [map_mul j, map_natCast, mul_left_comm, e]⟩⟩,
    fun σ _ T i₀ f W q V A E hT aux_sym_5432 hf hq q0 aux_sym_1323 hN ha O o ψ m => ?_⟩
  rw [pow_mul, ← map_pow]
  exact aux_sym_8248.ord L j _ _ A ((aux_sym_822 aux_sym_8147 fac hT (Nat.factorial_pos _) aux_sym_5432 h_step_4365 he hf hq q0 aux_sym_1323 hN ha).mono aux_sym_941 (dvd_mul_right _ _)
    (fun i => ⟨i, rfl⟩) subset_rfl) ψ m O o

theorem aux_lem_27308 : finsetDef_258 := aux_lem_15489 aux_sym_8147 aux_lem_21399 AuxNs366.aux_sym_4519

end aux_sym_6671.H.aux_sym_3900
