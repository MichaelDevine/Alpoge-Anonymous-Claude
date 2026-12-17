import Proofs.Matrix.MatrixLinearMapSubgroupIff
import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.Matrix.MatrixLinearMapSubgroupEq

namespace AuxNs4304.AuxNs98

open AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix aux_sym_4240 aux_sym_4240.aux_sym_7528 AuxNs3983

namespace AuxNs3902

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem eq_of_complex_lem_705 {t : ℚ} (h : ex (t : ℂ) = 1) : ∃ z : ℤ, t = 2 * z := by
  obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨z, ?_⟩
  have hπ : (Real.pi : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  have : (t : ℂ) = 2 * z := mul_left_cancel₀ hπ (by rw [hz]; ring)
  exact_mod_cast this

theorem linear_map_eq_lem_26 {L : AddSubgroup (aux_sym_9092 (Fin g))} (u : AddMonoid.End (aux_sym_9092 (Fin g) ⧸ L)) {N : ℕ}
    (N₀ : N ≠ 0) : ∃ y : aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin g), ∀ x, N • x ∈ AuxStruct291 (Fin g) →
      ((y x : aux_sym_9092 (Fin g)) : aux_sym_9092 (Fin g) ⧸ L) = u x := by
  let e₁ (i : Fin g) : aux_sym_9092 (Fin g) := (Pi.single i 1, 0)
  let e₂ (i : Fin g) : aux_sym_9092 (Fin g) := (0, Pi.single i 1)
  choose w₁ hw₁ using fun i =>
    QuotientAddGroup.mk_surjective (u (((N : ℚ)⁻¹ • e₁ i : aux_sym_9092 (Fin g)) : aux_sym_9092 (Fin g) ⧸ L))
  choose w₂ hw₂ using fun i =>
    QuotientAddGroup.mk_surjective (u (((N : ℚ)⁻¹ • e₂ i : aux_sym_9092 (Fin g)) : aux_sym_9092 (Fin g) ⧸ L))
  let y : aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin g) :=
    { toFun := fun x => ∑ i, ((N : ℚ) * x.1 i) • w₁ i + ∑ i, ((N : ℚ) * x.2 i) • w₂ i
      map_add' := fun x x' => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c x => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add,
          Finset.smul_sum, smul_smul]
        congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring_nf }
  refine ⟨y, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := AuxNs4764.aux_iff_lem_550.1 hx
  have h₁ (i) : (N : ℚ) * x.1 i = c.1 i := by
    simpa [nsmul_eq_mul] using congrFun (congrArg Prod.fst hc) i
  have h₂ (i) : (N : ℚ) * x.2 i = c.2 i := by
    simpa [nsmul_eq_mul] using congrFun (congrArg Prod.snd hc) i
  have hy : y x = ∑ i, c.1 i • w₁ i + ∑ i, c.2 i • w₂ i := by
    change ∑ i, ((N : ℚ) * x.1 i) • w₁ i + ∑ i, ((N : ℚ) * x.2 i) • w₂ i = _
    simp only [h₁, h₂, Int.cast_smul_eq_zsmul]
  have hsum : ∑ i, c.1 i • e₁ i + ∑ i, c.2 i • e₂ i = N • x := by
    rw [hc]
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
      simp [e₁, e₂, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, -zsmul_eq_mul]
  have hx' : x = ∑ i, c.1 i • ((N : ℚ)⁻¹ • e₁ i) + ∑ i, c.2 i • ((N : ℚ)⁻¹ • e₂ i) := calc
    x = (N : ℚ)⁻¹ • (N • x) := by rw [smul_comm]; exact (aux_eq_lem_4417 N₀ x).symm
    _ = _ := by
      rw [← hsum, smul_add, Finset.smul_sum, Finset.smul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  conv_rhs => rw [hx']
  simp only [hy, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul, map_add, map_sum,
    map_zsmul, hw₁, hw₂]

theorem aux_mem_lem_1800 (X : AuxNs3983 g k Γ) {x : aux_sym_9092 (Fin g)} (hx : aux_sym_574 X.lattice x) : k • x ∈ AuxStruct291 (Fin g) :=
  aux_mem_lem_899 fun l hl => (hx _ (X.exponent l hl)).elim fun z hz => ⟨-z, by
    rw [aux_eq_lem_15781, aux_eq_lem_9292, ← aux_eq_lem_7463, hz]
    push_cast
    ring⟩

theorem aux_lem_7042 (X : AuxNs3983 g k Γ) (σ : Γ) {x x' : aux_sym_9092 (Fin g)} (hx : aux_sym_574 X.lattice x)
    (e : X.action σ (x : aux_sym_9092 (Fin g) ⧸ X.lattice) = x') : aux_sym_574 X.lattice x' := by
  intro c hc
  have n₀ : k * k ≠ 0 := mul_ne_zero X.ne_zero X.ne_zero
  have m₀ : 2 * (k * k) ≠ 0 := mul_ne_zero two_ne_zero n₀
  have hn : (k * k) • x ∈ X.lattice := by
    rw [mul_smul]
    exact X.exponent _ (aux_mem_lem_1800 X hx)
  obtain ⟨b, hb, hb'⟩ := X.aux_mem_lem_1015 σ m₀ (((k * k : ℕ) : ℚ)⁻¹ • c)
  have nb : (k * k) • b ∈ X.lattice := hb' _ (by rw [aux_eq_lem_4417 n₀]; exact hc)
  have cancel (v : aux_sym_9092 (Fin g)) : ((2 * (k * k) : ℕ) : ℚ)⁻¹ • (2 * (k * k)) • v = v := by
    rw [smul_comm]
    exact aux_eq_lem_4417 m₀ v
  have ha : AuxNs3684 (X.action σ) (2 * (k * k)) ((2 * (k * k)) • x) ((2 * (k * k)) • x') := by
    rw [AuxNs3684, cancel, cancel, e]
  have key := X.aux_eq_lem_10131 n₀ (by rw [smul_comm]; exact nsmul_mem hn _) nb ha hb
  obtain ⟨z, hz⟩ := hx _ nb
  have h₂ : aux_sym_4960 ((2 * (k * k)) • x) b = 2 * z := by
    rw [aux_eq_lem_9292, ← hz, aux_eq_lem_7463]
    push_cast
    ring
  have h₃ : aux_sym_4960 ((2 * (k * k)) • x') (((k * k : ℕ) : ℚ)⁻¹ • c) = 2 * aux_sym_4960 x' c := by
    have : ((k * k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n₀
    rw [aux_eq_lem_9292, aux_eq_lem_5202]
    field_simp
    push_cast
    ring
  rw [h₂, h₃, show ex (((2 * z : ℚ)) : ℂ) = 1 by push_cast; exact AuxNs824.aux_lem_5761 z, map_one] at key
  obtain ⟨z', hz'⟩ := eq_of_complex_lem_705 key.symm
  exact ⟨z', by linarith⟩

theorem eq_of_linear_map_lem_63 (X : AuxNs3983 g k Γ) {T : aux_sym_9092 (AuxNs4571 (Fin g)) ≃ₗ[ℚ] aux_sym_9092 (AuxNs4571 (Fin g))} {l : ℕ}
    (z : aux_sym_5085 X.lattice T l) (σ : Γ) {a : aux_sym_9092 (AuxNs4571 (Fin g))} (ha : a ∈ AuxStruct291 _) : ∃ a' ∈ AuxStruct291 _, ∀ i,
      X.action σ (aux_sym_3763 i (T a) : aux_sym_9092 (Fin g) ⧸ X.lattice) = (aux_sym_3763 i (T a') : aux_sym_9092 (Fin g) ⧸ X.lattice) := by
  have N₀ : l * (k * k) ≠ 0 := mul_ne_zero z.ne (mul_ne_zero X.ne_zero X.ne_zero)
  obtain ⟨y, hy⟩ := linear_map_eq_lem_26 (X.action σ) N₀
  have low (x) (hx : x ∈ X.lattice) : (l * (k * k)) • x ∈ AuxStruct291 _ := nsmul_mem (X.le hx) _
  refine ⟨_, z.keep y (fun x hx => ?_) (fun x hx => ?_) a ha, fun i => ?_⟩
  · refine (QuotientAddGroup.eq_zero_iff _).1 ((hy x (low x hx)).trans ?_)
    rw [(QuotientAddGroup.eq_zero_iff _).2 hx, map_zero]
  · refine aux_lem_7042 X σ hx (hy x ?_).symm
    rw [show l * (k * k) = (l * k) * k by ring, mul_smul]
    exact nsmul_mem (aux_mem_lem_1800 X hx) _
  · rw [T.apply_symm_apply, eq_of_linear_map_lem_47]
    refine (hy _ ?_).symm
    rw [mul_comm, mul_smul]
    exact nsmul_mem (X.le (z.up a ha i)) _

end AuxNs3902

open AuxNs3902 in
theorem aux_sym_10490 : AuxNs3902 := by
  intro g k Γ X
  obtain ⟨T, l, z, i₀, d, d₁, retract⟩ := sum_eq_lem_210 X.le X.ne_zero X.exponent
  let q : Fin (8 * g) ≃ AuxNs4571 (Fin g) := Fintype.equivOfCardEq (by simp)
  have block := aux_lem_22501 fun _ : Fin 8 => X.aux_sym_5808
  obtain ⟨W, w, lin⟩ : ∃ W, aux_sym_4990 W ∧ matrixComplexDef_58 W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := eq_of_linear_map_lem_61 z.sp
    obtain ⟨-, s, w₂⟩ := det_ne_zero_of_linear_map_lem_2 block (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (aux_sym_152 a) :)⟩
  obtain ⟨⟨_, _, j, s⟩, _, _, j', s'⟩ := And.intro (aux_sym_1873 w) (aux_sym_1873 block)
  have back : matrixComplexDef_58 _ W T.symm.toLinearMap := (s'.aux_sym_378 s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show j' z (T a) = T (j z a) from ((s.aux_sym_378 s').1 lin z a).symm]
    simp
  let φ (i : Fin 8) := (aux_sym_3763 i ∘ₗ T.toLinearMap) ∘ₗ aux_sym_816 q.symm
  let ψ (i : Fin 8) := aux_sym_816 q ∘ₗ T.symm.toLinearMap ∘ₗ inj (m := fun _ : Fin 8 => Fin g) i
  have pi (i a) : φ i (aux_sym_816 q (T.symm a)) = aux_sym_3763 i a :=
    congrArg (aux_sym_3763 i) ((congrArg T (aux_eq_lem_9121 q.symm _)).trans (T.apply_symm_apply a))
  have aux_sym_2944 (i j a) : φ i (ψ j a) = if i = j then a else 0 := (pi i _).trans (Pi.single_apply _ _ _)
  have low (a) (o : ∀ i, φ i a ∈ X.lattice) : a ∈ AuxStruct291 _ := by
    simpa only [aux_eq_lem_9121] using aux_mem_lem_990 q (z.low (aux_sym_816 q.symm a) o)
  have isometry (a b) : ∑ i, aux_sym_4960 (φ i a) (φ i b) = aux_sym_4960 a b :=
    ((sum_eq_lem_182 _ _).symm.trans (z.sp _ _)).trans (aux_eq_lem_918 q.symm a b)
  have reindex : matrixComplexDef_58 (W.submatrix q q) W (aux_sym_816 q.symm) := by simpa using of_matrix_complex_lem_116 q.symm (W.submatrix q q)
  have down (i) : matrixComplexDef_58 _ _ (φ i) := of_matrix_linear_map_lem_5 reindex (of_matrix_linear_map_lem_5 lin (aux_lem_31260 i))
  have up (i) : matrixComplexDef_58 _ _ (ψ i) := of_matrix_linear_map_lem_5 (of_matrix_linear_map_lem_5 (aux_lem_32734 (W := fun _ : Fin 8 => X.Ω) i) back) (of_matrix_complex_lem_116 q W)
  have move (σ a) : ∃ a', ∀ i, X.action σ (φ i a : aux_sym_9092 (Fin g) ⧸ X.lattice) = (φ i a' : aux_sym_9092 (Fin g) ⧸ X.lattice) := by
    choose x hx using fun i => QuotientAddGroup.mk_surjective (X.action σ (φ i a))
    exact ⟨_, fun i => (hx i).symm.trans (congrArg _ (pi i (aux_sym_229 x)).symm)⟩
  obtain ⟨Φ, hΦ⟩ := aux_eq_lem_8208 X.action (fun i => (QuotientAddGroup.mk' _).comp (φ i).toAddMonoidHom) (AuxStruct291 _)
    (fun a o => low a fun i => (QuotientAddGroup.eq_zero_iff _).1 (o i)) move fun σ a o => by
      obtain ⟨a', m, h⟩ := eq_of_linear_map_lem_63 X z σ (aux_mem_lem_990 q.symm o)
      refine ⟨aux_sym_816 q a', aux_mem_lem_990 q m, fun i => (h i).trans ?_⟩
      change _ = ((aux_sym_3763 i (T (aux_sym_816 q.symm (aux_sym_816 q a'))) : aux_sym_9092 (Fin g)) : aux_sym_9092 (Fin g) ⧸ X.lattice)
      rw [show aux_sym_816 q.symm (aux_sym_816 q a') = a' from aux_eq_lem_9121 q.symm a']
  have h_step_52826 (σ) (a a' : aux_sym_9092 (Fin (8 * g))) (e : Φ σ a = a') (i : Fin 8) :
      X.action σ (l • φ i a : aux_sym_9092 (Fin g)) = (l • φ i a' : aux_sym_9092 (Fin g)) := by
    obtain ⟨c, hc⟩ := move σ a
    rw [QuotientAddGroup.mk_nsmul, map_nsmul, hc, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_iff_sub_mem,
      ← smul_sub, ← map_sub]
    exact z.up _ (aux_mem_lem_990 q.symm (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e))) i
  have law (σ) := X.aux_decl_258 (aux_lem_14191 q w) down isometry z.ne (fun a o i => z.up _ (aux_mem_lem_990 q.symm o) i) σ
    (u := Φ σ) (h_step_52826 σ)
  let Y : AuxNs3983 (8 * g) 1 Γ := ⟨W.submatrix q q, AuxStruct291 _, Φ, aux_lem_14191 q w, one_ne_zero, le_rfl,
    fun l o => by rwa [one_smul], fun σ => (law σ).1, fun σ => (law σ).2⟩
  obtain ⟨N, aux_sym_9056, hN⟩ := sum_eq_of_linear_map_lem_4 X.aux_sym_5808 (aux_lem_14191 q w) up (Pi.single i₀ 1)
  obtain ⟨Q, aux_sym_6863, hQ⟩ := sum_eq_of_linear_map_lem_4 (aux_lem_14191 q w) X.aux_sym_5808 down d
  have hN' (a) : N (aux_sym_152 a) = aux_sym_152 (ψ i₀ a) := by
    rw [hN]
    simp [Pi.single_apply, -zsmul_eq_mul]
  have hQ' (a) : Q (aux_sym_152 a) = aux_sym_152 ((∑ i, d i • φ i) a) := by
    rw [hQ]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  let ψ' : Hom X Y := ⟨ψ i₀, N.toLinearMap, hN', aux_sym_9056.1, fun a o => low _ fun i => by
    rw [aux_sym_2944]
    split_ifs
    exacts [o, zero_mem _], fun σ a a' e => hΦ σ _ _ fun i => by
      change X.action σ (φ i (ψ i₀ a) : aux_sym_9092 (Fin g) ⧸ X.lattice) = (φ i (ψ i₀ a') : aux_sym_9092 (Fin g) ⧸ X.lattice)
      rw [aux_sym_2944, aux_sym_2944]
      split_ifs
      · exact e
      · rw [QuotientAddGroup.mk_zero, map_zero]⟩
  let χ : Hom Y X := ⟨∑ i, d i • φ i, Q.toLinearMap, hQ', aux_sym_6863.1, fun a o => by
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply]
    exact retract _ (aux_mem_lem_990 q.symm o), fun σ a a' e => by
      obtain ⟨c, hc⟩ := move σ a
      have m := retract _ (aux_mem_lem_990 q.symm (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e)))
      change _ = ((∑ i, d i • φ i (a' : aux_sym_9092 (Fin (8 * g))) : aux_sym_9092 (Fin g)) : aux_sym_9092 (Fin g) ⧸ X.lattice)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul,
        map_sum, map_zsmul, hc]
      have : ((∑ i, d i • φ i c : aux_sym_9092 (Fin g)) : aux_sym_9092 (Fin g) ⧸ X.lattice) = ((∑ i, d i • φ i a' : aux_sym_9092 (Fin g)) :) := by
        rw [QuotientAddGroup.eq_iff_sub_mem, ← Finset.sum_sub_distrib]
        simp only [← smul_sub, ← map_sub]
        exact m
      simpa only [QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul] using this⟩
  refine ⟨Y, ψ', χ, ⟨fun x y => ?_, fun a o => ?_⟩, fun x => ?_⟩
  · refine aux_lem_32952.induction_on₂ (p := fun x y => sym (N x) (N y) = sym x y)
      (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => ?_) x y
    rw [hN', hN', aux_eq_lem_2617, aux_eq_lem_2617, ← isometry]
    simp [aux_sym_2944, apply_ite, ite_apply, aux_eq_lem_8131]
  · have m := retract _ (aux_mem_lem_990 q.symm o)
    have e : ∑ j, d j • φ j (ψ i₀ a) = a := by simp [aux_sym_2944, d₁, -zsmul_eq_mul]
    rwa [show ∑ j, d j • aux_sym_3763 j (T (aux_sym_816 q.symm (ψ i₀ a))) = a from e] at m
  · refine aux_lem_32952.induction_on (p := fun x => Q (N x) = x) x (isClosed_eq (by fun_prop) (by fun_prop))
      fun a => ?_
    rw [hN', hQ']
    simp [LinearMap.sum_apply, aux_sym_2944, d₁, -zsmul_eq_mul]

end AuxNs4304.AuxNs98
