import Proofs.NumberField.NumberFieldPadicMatrixEq4
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly157

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open aux_sym_4729.X
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs5426
open Matrix NumberField Finset AuxNs2578
open aux_sym_7836 (aux_sym_10647)
open E (AuxStruct297)
variable {D D' : AuxStruct54} {i : AuxStruct101 D D'} {c q : ℕ} {s : AuxNs2662 i c q}
set_option maxHeartbeats 800000 in
theorem aux_lem_22005 [aux_sym_4729.T.Sc] [aux_sym_4729.T.AuxNs302 AuxStruct54] [aux_sym_1382] (aux_sym_8339 : aux_sym_6671.aux_sym_6929.T.numberFieldFinrankComplexDef_4) (aux_sym_7180 : aux_sym_6671.aux_sym_6929.T.auxDef_12483) (aux_sym_2003 : aux_sym_6671.aux_sym_6929.T.aux_sym_8900) (la : aux_sym_6671.aux_sym_6929.T.auxDef_2849) (lb : aux_sym_6671.aux_sym_6929.T.auxDef_9279) (aux_sym_7933 : auxDef_12188) (h_step_10041 : aux_sym_6671.aux_sym_6929.T.auxDef_10127) (aux_sym_7138 : AuxNs3054) (aux_sym_2094 : coprimeNormDef) : aux_sym_6671.aux_sym_6929.T.finrankDef_49 := by
  intro D D' c f
  by_cases h_step_31792 : W.auxDef_194 D
  swap
  · exact ⟨0, 0, fun _ _ => ⟨0, fun _ _ s => (h_step_31792 s.hy.1).elim⟩⟩
  obtain ⟨aux_sym_3044, aux_sym_8339⟩ := aux_sym_8339 D h_step_31792 f
  obtain ⟨c₁, hc⟩ : ∃ x, x = aux_sym_3044 + c + f + 2 := ⟨_, rfl⟩
  have h_step_34483 := aux_sym_4729.T.aux_sym_6738.aux_sym_3724 hc.le
  obtain ⟨aux_sym_8497, aux_sym_7180⟩ := aux_sym_7180 c₁
  obtain ⟨Cb, aux_sym_2003⟩ := aux_sym_2003 c₁
  obtain ⟨a₁, la⟩ := la c₁
  obtain ⟨a₂, lb⟩ := lb c₁
  obtain ⟨a₃, h_step_10041⟩ := h_step_10041 c₁
  refine ⟨c₁, a₁ + a₂ + a₃, fun C hC => ?_⟩
  obtain ⟨x₁, la⟩ := la C (by omega)
  obtain ⟨x₂, lb⟩ := lb C (by omega)
  obtain ⟨x₃, h_step_10041⟩ := h_step_10041 C (by omega)
  obtain ⟨e₁, h₁⟩ : ∃ x, x = 1 + (2 * c₁).factorial + aux_sym_3044 := ⟨_, rfl⟩
  have h_step_45321 := aux_sym_4729.T.aux_sym_6738.aux_sym_3724 h₁.le
  obtain ⟨C', hC'⟩ : ∃ x, x = x₁ + x₂ + 4 * C + 1 + (e₁ + (e₁ + 1 + 1) * Cb) * (aux_sym_8497 + Cb + 1) := ⟨_, rfl⟩
  have h_step_8073 := aux_sym_4729.T.aux_sym_6738.aux_sym_3724 hC'.le
  refine ⟨C', fun i q s τ hf => ?_⟩
  obtain ⟨h_step_46425, _, aux_sym_5884⟩ := s.fl.2.2.2.2.2.2
  obtain ⟨D₁, aux_sym_5581, n1, hqb, ⟨b₀⟩⟩ := aux_sym_8339 i.F s.ε s.fl.1 hf (fun x y => (s.fl.2.2.2.1 x y).2) s.aux_sym_5284.1.fa.1 (fun z =>
    s.aux_sym_5284.1.mu.2.2.2.1 (by rw [← s.aux_sym_5284.1.fa.2.1, z, zero_mul, zero_mulVec])) s.aux_sym_5284.1.fa.2.2.1 s.aux_sym_5284.1.fa.2.2.2
  obtain ⟨q₀, hq₀⟩ : ∃ x, x = q * (2 * c₁).factorial * aux_sym_5581 := ⟨_, rfl⟩
  have q0 : 0 < q₀ := hq₀ ▸ mul_pos (mul_pos s.aux_sym_638.1.pt.2.1 (Nat.factorial_pos _)) b₀.aux_sym_10091.2.1
  have qq : q ∣ q₀ := hq₀ ▸ (dvd_mul_right _ _).mul_right _
  have b := mono b₀ (hq₀ ▸ dvd_mul_left _ _) q0
  obtain ⟨δ, w, t, δ₀, m, h_step_52365, aux_sym_6707, h_step_46040, co, m0, hm, aux_sym_1254, aux_sym_2363, tb⟩ := aux_sym_2003 D D' D₁ i c q q₀ s τ b qq (by omega) (by omega) (aux_sym_5615 τ)
  replace aux_sym_7180 := aux_sym_7180 D D' D₁ i c q q₀ s τ b δ w δ₀ (hq₀ ▸ mul_dvd_mul_left _ (Int.natAbs_dvd_natAbs.2 b₀.aux_sym_10091.2.2.2.1)) (by omega)
    aux_sym_6707 h_step_46040 co
  obtain ⟨q₁, hq₁⟩ : ∃ x, x = (q₀ * m) ^ (aux_sym_8497 + Cb + 1) := ⟨_, rfl⟩
  have aux_sym_1323 : 0 < q₁ := by rw [hq₁]; positivity
  have dq : ∀ k, k ≤ aux_sym_8497 + Cb + 1 → q₀ ^ k ∣ q₁ := fun k h =>
    hq₁ ▸ (pow_dvd_pow_of_dvd (dvd_mul_right _ _) _).trans (pow_dvd_pow _ h)
  have d1 : q₀ ∣ q₁ := pow_one q₀ ▸ dq 1 (by omega)
  have nb : ∀ l : aux_sym_7730, ‖((q₀ * m : ℕ) : ℚ_[l]) ^ Cb‖⁻¹ ≤ (l.1 : ℝ) ^ q₁.factorization l := fun l => by
    rw [← Nat.cast_pow, aux_sym_2804 l (by positivity), inv_inv]
    exact pow_le_pow_right₀ (aux_decl_269 l).le ((Nat.factorization_le_iff_dvd (by positivity) aux_sym_1323.ne').2
      (hq₁ ▸ pow_dvd_pow _ (by omega)) l)
  have pd : ∀ (l : aux_sym_7730) x k, x ≤ k * q₁.factorization l → l.1 ^ x ∣ q₁ ^ k := fun l x k h => (pow_dvd_pow _ h).trans (by
    rw [pow_mul']; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ _) _)
  have om : ∀ l ∈ τ.𝓛, ¬ τ.r l * l.1 ^ (τ.a l + 2 * C * q₁.factorization l) < l.1 → τ.a l ≤ 2 * C * q₁.factorization l :=
    fun l m h => by_contra fun k => h (by
      obtain ⟨-, -, -, aux_sym_6612, r1, -⟩ := τ.pl l m
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (aux_decl_269 l).le (by omega : _ ≤ 2 * τ.a l - 2 + 1)) aux_sym_6612.le).trans_lt ?_
      rw [pow_succ, ← mul_assoc]
      exact mul_lt_of_lt_one_left (one_pos.trans (aux_decl_269 l)) r1)
  classical
  let τ' : aux_sym_5232 s := { τ with
    𝓛 := τ.𝓛.filter fun l => τ.r l * l.1 ^ (τ.a l + 2 * C * q₁.factorization l) < l.1
    pl := fun l m => τ.pl l (mem_filter.1 m).1 }
  have aux_sym_1990 : ∀ l : aux_sym_7730, aux_sym_8265 l t ∈ G D₁.L ℚ_[l] ⊓ aux_decl_411 {(aux_sym_8265 l δ).1, (aux_sym_8265 l w).1} := fun l => ⟨((aux_sym_2094 D₁).1 t aux_sym_2363.1.1).1 l, aux_iff_lem_443.2 (by
    have k : ∀ a : aux_sym_5566 D₁.n, a.1 ∈ ({δ.1, w.1} : Set _) → (aux_sym_8265 l a).1 * (aux_sym_8265 l t).1 = (aux_sym_8265 l t).1 * (aux_sym_8265 l a).1 := fun a h => by
      rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, show a * t = t * a from Units.ext (aux_iff_lem_443.1 aux_sym_2363.2 _ h)]
    rintro _ (rfl | rfl)
    exacts [k δ (Or.inl rfl), k w (Or.inr rfl)])⟩
  have key : ∀ l : aux_sym_7730, ∃ (aux_sym_4070 : aux_sym_9710 D₁.n l) (K' P : _) (e : _) (x I J : ℕ), aux_sym_9554 D₁.L K' P (aux_sym_8265 l δ) (aux_sym_8265 l w) aux_sym_4070 e x I J ∧
      l.1 ^ x ∣ q₁ ^ C' * τ'.N ^ 2 ∧ (l.1 ∣ i.p * i.p' → x = 0) ∧ (l.1 = 3 → 0 < x) ∧ (¬ τ.B → aux_sym_4070 = aux_sym_8265 l t) ∧
      (l ∈ τ'.𝓛 → ∃ d : aux_sym_5268 D₁.L l c₁ (τ.a l) (q₁.factorization l) τ.B (aux_sym_8265 l δ) (aux_sym_8265 l w) aux_sym_4070, 0 < x ∧ K' = d.K' ∧ P = d.P C ∧
        e = d.e ∧ I * l.1 ^ τ.a l ≤ l.1 ^ (C' * q₁.factorization l) * J ∧
        b.aux_sym_6097 (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x) ∧ (l ∉ τ'.𝓛 → (τ.B → aux_sym_4070 = 1) ∧ K' = aux_sym_5953 D₁.L l ∧
        P = aux_sym_10459 D₁.L (aux_sym_10744 l) (l.1 ^ (3 * x))⁻¹ ∧ e = 0 ∧ I = 1 ∧ J = 1) := fun l => by
    by_cases aux_sym_2765 : l ∈ τ'.𝓛
    · have m' := (mem_filter.1 aux_sym_2765).1
      have a0 := (τ.pl l m').2.1
      obtain ⟨-, t₀, d, -, aux_sym_3262⟩ := aux_sym_7180 l m' (q₁.factorization l) (by
        simpa using (Nat.factorization_le_iff_dvd (by positivity) aux_sym_1323.ne').2 (dq aux_sym_8497 (by omega)) l)
      have aux_sym_3308 : ∀ x, x ≤ C' → l.1 ^ (2 * τ.a l + x * q₁.factorization l) ∣ q₁ ^ C' * τ'.N ^ 2 := fun x h => by
        rw [add_comm, pow_add, pow_mul' _ 2]
        exact mul_dvd_mul (pd l _ _ (Nat.mul_le_mul_right _ h)) (pow_dvd_pow_of_dvd (dvd_prod_of_mem _ aux_sym_2765) 2)
      have up : ∀ x J, x ≤ C' → l.1 ^ (x * q₁.factorization l) * J ≤ l.1 ^ (C' * q₁.factorization l) * J := fun x J h =>
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right l.2.pos (Nat.mul_le_mul_right _ h))
      by_cases hB : τ.B
      · obtain ⟨I, J, lo, aux_sym_1771⟩ := lb _ _ _ _ _ _ _ _ _ d hB
        exact ⟨_, _, _, _, _, I, J, lo, aux_sym_3308 _ (by omega), fun h => ((τ.pl l m').1 h).elim, fun _ => by omega, fun h => (h hB).elim,
          fun _ => ⟨d, by omega, rfl, rfl, rfl, aux_sym_1771.trans (up _ _ (by omega)), aux_sym_3262⟩, fun h => (h aux_sym_2765).elim⟩
      · let d' : aux_sym_5268 D₁.L l c₁ (τ.a l) (q₁.factorization l) τ.B (aux_sym_8265 l δ) (aux_sym_8265 l w) (aux_sym_8265 l t) := { d with
          aux_sym_2926 := ⟨d.aux_sym_2926.1, d.aux_sym_2926.2.1, d.aux_sym_2926.2.2.1, aux_lem_804 (((tb l).2.2 m').2 _ _ d aux_sym_3262) (nb l)⟩
          tt := ⟨aux_sym_1990 l, fun h => (hB h).elim, d.tt.2.2⟩ }
        obtain ⟨J, lo, aux_sym_1771⟩ := la _ _ _ _ _ _ _ _ _ d' hB
        exact ⟨_, _, _, _, _, 1, J, lo, aux_sym_3308 _ (by omega), fun h => ((τ.pl l m').1 h).elim, fun _ => by omega, fun _ => rfl,
          fun _ => ⟨d', by omega, rfl, rfl, rfl, (one_mul _).trans_le (aux_sym_1771.trans (up _ _ (by omega))), aux_sym_3262⟩, fun h => (h aux_sym_2765).elim⟩
    obtain ⟨x, x1, aux_sym_9368, aux_sym_9616, aux_sym_647⟩ : ∃ x, x ≤ C' * q₁.factorization l ∧ (l.1 ∣ i.p * i.p' → x = 0) ∧ (l.1 = 3 → 0 < x) ∧
        aux_sym_5701 (aux_sym_10744 l) (l.1 ^ x) (aux_sym_8265 l t) := by
      by_cases pp : l.1 ∣ i.p * i.p'
      · exact ⟨0, zero_le, fun _ => rfl, fun h => absurd (Nat.eq_one_of_dvd_coprimes s.hy.2.2.2.2.2.1 pp h.dvd) l.2.ne_one,
          (pow_zero (l.1 : ℝ)).symm ▸ (tb l).1 pp⟩
      refine ⟨_, le_rfl, fun h => (pp h).elim, fun h => mul_pos (by omega) (l.2.factorization_pos_of_dvd aux_sym_1323.ne' (Dvd.dvd.trans (by
        rw [h, hq₀]; exact ((Nat.dvd_factorial three_pos (by omega)).mul_left _).mul_right _) d1)), ?_⟩
      have := Nat.mul_le_mul_right (q₁.factorization l) (by omega : 4 * C + 1 ≤ C')
      by_cases m' : l ∈ τ.𝓛
      · have := om l m' fun h => aux_sym_2765 (mem_filter.2 ⟨m', h⟩)
        refine aux_lem_804 ((tb l).2.2 m').1 ((mul_le_mul_of_nonneg_right (nb l) (by positivity)).trans ?_)
        rw [← pow_add]
        exact pow_le_pow_right₀ (aux_decl_269 l).le (by linarith)
      · exact aux_lem_804 ((tb l).2.1 m') ((nb l).trans (pow_le_pow_right₀ (aux_decl_269 l).le (Nat.le_mul_of_pos_left _ (by omega))))
    by_cases hB : τ.B
    · exact ⟨1, _, _, 0, x, 1, 1, aux_sym_7933 _ _ _ _ _ _ _ _ (one_mem _) (aux_lem_804 ⟨aux_lem_25994, aux_lem_25994⟩ (one_le_pow₀ (aux_decl_269 l).le)) aux_sym_9616,
        (pd l _ _ x1).mul_right _, aux_sym_9368, aux_sym_9616, fun h => (h hB).elim, fun h => (aux_sym_2765 h).elim, fun _ => ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨_, _, _, 0, x, 1, 1, aux_sym_7933 _ _ _ _ _ _ _ _ (aux_sym_1990 l) aux_sym_647 aux_sym_9616, (pd l _ _ x1).mul_right _, aux_sym_9368, aux_sym_9616, fun _ => rfl,
        fun h => (aux_sym_2765 h).elim, fun _ => ⟨fun h => (hB h).elim, rfl, rfl, rfl, rfl, rfl⟩⟩
  choose aux_sym_4070 K' P e x I J aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_9236 aux_sym_4183 aux_sym_7150 aux_sym_9378 using key
  choose d aux_sym_7150 using aux_sym_7150
  have aux_sym_3759 : 0 < q₁ ^ C' * τ'.N ^ 2 := mul_pos (pow_pos aux_sym_1323 _) (pow_pos (prod_pos fun l _ => pow_pos l.2.pos _) _)
  obtain ⟨M, aux_sym_1090, M2⟩ := aux_lem_33366 x aux_sym_3759 aux_sym_5555
  have M0 := Nat.pos_of_dvd_of_pos aux_sym_1090 aux_sym_3759
  have aux_sym_6412 : ∀ l : aux_sym_7730, l.1 ∣ M ↔ 0 < x l := fun l => by rw [l.2.dvd_iff_one_le_factorization M0.ne', M2]; rfl
  have aux_sym_6948 : ∀ l : aux_sym_7730, l ∈ M.primeFactors.subtype Nat.Prime ↔ l.1 ∣ M := fun l =>
    mem_subtype.trans ((Nat.mem_primeFactors_of_ne_zero M0.ne').trans (and_iff_right l.2))
  refine ⟨τ', q₁, ?_, ?_, ⟨⟨D₁, mono b d1 aux_sym_1323, M, δ, w, ⟨K', P, aux_sym_4070, e, I, J, _, ⟨b.aux_sym_10091.1, M0, (aux_sym_6412 ⟨3, Nat.prime_three⟩).2 (aux_sym_9236 _ rfl), aux_sym_6948⟩,
    fun l => (M2 l).symm ▸ aux_sym_5336 l, ?_⟩, d, ⟨qq.trans d1, by omega, by omega, Nat.coprime_of_dvd fun k aux_sym_8905 a b =>
      ((aux_sym_6412 ⟨k, aux_sym_8905⟩).1 a).ne' (aux_sym_3657 _ b), aux_sym_1090⟩, ⟨h_step_52365, aux_sym_6707, fun a h => ⟨(aux_sym_1254 a h).1, aux_lem_32512 (aux_sym_1254 a h).2.1 (dq _ (by omega)) aux_sym_1323, (aux_sym_1254 a h).2.2⟩⟩,
    fun l m => let ⟨a, b, c, d, e, f⟩ := aux_sym_7150 l m; ⟨(aux_sym_6948 l).2 ((aux_sym_6412 l).2 a), b, c, d, e, (mem_filter.1 m).2, f.on, f.off⟩,
    fun l m => (M2 l).symm ▸ (aux_sym_9378 l m).2⟩⟩⟩
  · have aux_sym_10278 : 2 ≤ q + 2 := by omega
    have h0 : q₀ ≤ (q + 2) ^ e₁     := by
      rw [hq₀, h₁, pow_add, pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by rw [pow_one]; omega) (aux_sym_1813 aux_sym_10278 _)) (hqb.trans (Nat.pow_le_pow_left (by omega) _))
    refine hq₁ ▸ (aux_sym_32 (a :=     e₁ + (e₁ + 1 + 1) * Cb) ?_ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    rw [pow_add]
    exact Nat.mul_le_mul h0 (hm.trans (aux_sym_32 (aux_le_lem_4116 aux_sym_10278 h0 (aux_sym_10278.trans_eq (pow_one _).symm)) _))
  · rw [aux_sym_5232.N, ← prod_filter_not_mul_prod_filter τ.𝓛 fun l => τ.r l * l.1 ^ (τ.a l + 2 * C * q₁.factorization l) < l.1]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (pow_pos aux_sym_1323 _) (prod_mem_of_finset_lem_20 _ _ fun l m => pd l _ _
      ((om l (mem_filter.1 m).1 (mem_filter.1 m).2).trans (Nat.mul_le_mul_right _ (by omega)))))
  · by_cases hB : τ.B
    · obtain ⟨a, a1, a2⟩ := aux_sym_7138 D₁ b.aux_sym_10091.1 τ'.𝓛 aux_sym_4070 M M0 (fun l m => (h_step_10041 _ _ _ _ _ _ _ _ _ (d l m) hB).1) fun l m => (aux_sym_9378 l m).1 hB
      exact ⟨a, a1, fun l => (aux_sym_5336 l).aux_sym_5807.2.2.1 (by rw [← M2, ← aux_sym_2804 l M0]; exact a2 l)⟩
    · exact ⟨t, aux_sym_2363.1, fun l => by rw [aux_sym_4183 l hB, inv_mul_cancel]; exact one_mem _⟩
end aux_sym_6671.aux_sym_6929.AuxNs5426
