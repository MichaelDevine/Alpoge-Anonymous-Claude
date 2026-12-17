import Proofs.NumberField.NumberFieldMvpolyPolyDefs3
import Proofs.Matrix.MatrixLinearMapRingHomEq8

namespace AuxNs4304.AuxNs108

open AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix aux_sym_4240 aux_sym_4240.aux_sym_7528 AuxNs3983 AuxNs98 AuxNs98.AuxNs3902

namespace IntermediateFieldNumberFieldNs43

section
open AuxNs1944 AuxNs372 aux_sym_2950.T Module
variable {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem sum_eq_lem_949 {L : AddSubgroup (aux_sym_9092 n)} (h : L ≤ aux_sym_1701.AuxStruct291 n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ aux_sym_1701.AuxStruct291 n, m • a ∈ L) : ∃ T l, aux_sym_5085 L T l ∧
      (∃ (i : _) (c : Fin 8 → ℤ), c i = 1 ∧ ∀ a ∈ aux_sym_1701.AuxStruct291 _, ∑ j, c j • aux_sym_3763 j (T a) ∈ L) ∧
      ∀ (j : Fin 8) (x : aux_sym_9092 n), T.symm (inj (m := fun _ : Fin 8 => n) j x) ∈ aux_sym_1701.AuxStruct291 _ → x ∈ L := by
  classical
  obtain ⟨A, s, a₁, a₂, e⟩ := matrix_eq_lem_279 m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : aux_sym_9092 (AuxNs4571 n) →ₗ[ℚ] Fin 4 → aux_sym_9092 n := LinearMap.pi fun i => aux_sym_3763 (σ (.inl i))
  let q : aux_sym_9092 (AuxNs4571 n) →ₗ[ℚ] Fin 4 → aux_sym_9092 n := LinearMap.pi fun i => aux_sym_3763 (σ (.inr i))
  have all : ∀ {P : aux_sym_9092 n → Prop} {a : aux_sym_9092 (AuxNs4571 n)}, (∀ i, P (p a i)) → (∀ i, P (q a i)) →
      ∀ i, P (aux_sym_3763 i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have aux_sym_6786 : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨aux_sym_229 fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, aux_sym_4960 a b = linearMapSumDef_10 (p a) (p b) + linearMapSumDef_10 (q a) (q b) := fun a b => by
    rw [sum_eq_lem_182, ← σ.sum_comp, Fintype.sum_sum_type, sum_eq_lem_436, sum_eq_lem_436]
    rfl
  let r := q - matrixLinearMapSumDef_2 A ∘ₗ p
  let L' : AddSubgroup (aux_sym_9092 (AuxNs4571 n)) :=
    { carrier := {a | (∀ i, p a i ∈ auxDef_7380 L) ∧ ∀ i, r a i ∈ L}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun x y => by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact ⟨fun i => add_mem (x.1 i) (y.1 i), fun i => add_mem (x.2 i) (y.2 i)⟩
      neg_mem' := fun x => by
        rw [Set.mem_ofPred_eq, map_neg, map_neg]
        exact ⟨fun i => neg_mem (x.1 i), fun i => neg_mem (x.2 i)⟩ }
  have le : L ≤ auxDef_7380 L := fun a p b q => aux_eq_lem_3110 (h p) (h q)
  have low : ∀ a, (∀ i, aux_sym_3763 i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (mem_of_matrix_lem_46 A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • aux_sym_3763 i a ∈ aux_sym_1701.AuxStruct291 n := fun a x =>
    all (P := fun y => m • y ∈ aux_sym_1701.AuxStruct291 n) (fun i => aux_mem_lem_971 k (x.1 i)) fun i => aux_mem_lem_971 k (by
      have := add_mem (le (x.2 i)) (mem_of_matrix_lem_46 A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : AuxNs3292 (M := ⊥) 1 m L' := ⟨m0, fun a => (iff_of_matrix_lem_40 h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := aux_sym_6786 u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => aux_iff_lem_672.2 fun i => map_nsmul (aux_sym_3763 i) m a ▸ up a x i, fun g a a' x y => by
      have := aux_iff_lem_672.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i => map_nsmul (aux_sym_3763 i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : AuxStruct297) :=
    { to_finiteDimensional := (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ aux_sym_4014)) }
  obtain ⟨T, t₁, t₂⟩ := st.aux_decl_210
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (aux_sym_3763 i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    ⟨σ (.inr 0), fun j => Sum.elim (fun i => -A 0 i) (Pi.single 0 1) (σ.symm j), by simp, fun a x => ?_⟩,
    fun j x hx => ?_⟩
  rotate_left
  · convert ((t₂ _).2 x).2 0 using 1
    change _ = q _ 0 - matrixLinearMapSumDef_2 A (p _) 0
    rw [← σ.sum_comp, Fintype.sum_sum_type, sum_eq_of_matrix_lem_73]
    simp [p, q, Pi.single_apply, sub_eq_neg_add]
  · have hL' : inj (m := fun _ : Fin 8 => n) j x ∈ L' := by
      simpa only [T.apply_symm_apply] using (t₂ _).2 hx
    obtain ⟨i | i, rfl⟩ := σ.surjective j
    · have hp : p (inj (m := fun _ : Fin 8 => n) (σ (.inl i)) x) = Pi.single i x := by
        funext i'
        simp [p, aux_eq_lem_11936, Pi.single_apply]
      have hq : q (inj (m := fun _ : Fin 8 => n) (σ (.inl i)) x) = 0 := by
        funext i'
        simp [q, aux_eq_lem_11936]
      have hx : x ∈ auxDef_7380 L := by simpa [hp] using hL'.1 i
      have hA (i') : A i' i • x ∈ L := by
        have := hL'.2 i'
        simp only [r, LinearMap.sub_apply, LinearMap.comp_apply, hp, hq] at this
        rw [Pi.sub_apply, sum_eq_of_matrix_lem_73] at this
        simpa [Pi.single_apply, -zsmul_eq_mul] using this
      have hs : s • x ∈ L := by
        have hs : s = ∑ i', A i' i * A i' i := by
          simpa [Matrix.mul_apply] using (congrFun (congrFun a₂ i) i).symm
        rw [hs, Finset.sum_smul]
        exact sum_mem fun i' _ => by rw [mul_smul]; exact zsmul_mem (hA i') _
      have hm : (m * m) • x ∈ L := by
        rw [mul_smul]
        exact k _ (aux_mem_lem_971 k hx)
      have one : ((m * m : ℕ) : ℤ) - s = 1 := by push_cast; linarith
      have hm' : ((m * m : ℕ) : ℤ) • x ∈ L := by rw [natCast_zsmul]; exact hm
      have := sub_mem hm' hs
      rwa [← sub_smul, one, one_smul] at this
    · have hp : p (inj (m := fun _ : Fin 8 => n) (σ (.inr i)) x) = 0 := by
        funext i'
        simp [p, aux_eq_lem_11936]
      have hq : q (inj (m := fun _ : Fin 8 => n) (σ (.inr i)) x) = Pi.single i x := by
        funext i'
        simp [q, aux_eq_lem_11936, Pi.single_apply]
      have := hL'.2 i
      simpa [r, hp, hq] using this
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - matrixLinearMapSumDef_2 A _ i = y (_ - matrixLinearMapSumDef_2 A _ i)
  rw [map_sub, sum_eq_of_matrix_lem_73, sum_eq_of_matrix_lem_73, map_sum]
  simp only [map_zsmul]
  rfl

end

end IntermediateFieldNumberFieldNs43

open IntermediateFieldNumberFieldNs43 in
theorem aux_sym_6896 : auxDef_8125 := by
  intro g k Γ X
  obtain ⟨T, l, z, ⟨i₀, d, d₁, retract⟩, reflect⟩ := sum_eq_lem_949 X.le X.ne_zero X.exponent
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
  have sum (a) : ∑ i, ψ i (φ i a) = a := by
    have glue : ∑ i, inj (m := fun _ : Fin 8 => Fin g) i (aux_sym_3763 i (T (aux_sym_816 q.symm a))) = T (aux_sym_816 q.symm a) := by
      refine Prod.ext (funext fun ⟨j, x⟩ => ?_) (funext fun ⟨j, x⟩ => ?_) <;>
        simp [inj, aux_sym_229, aux_sym_3763, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, apply_ite, ite_apply,
          LinearMap.funLeft_apply]
    change ∑ i, aux_sym_816 q (T.symm (inj (m := fun _ : Fin 8 => Fin g) i (aux_sym_3763 i (T (aux_sym_816 q.symm a))))) = a
    rw [← map_sum, ← map_sum, glue, T.symm_apply_apply, aux_eq_lem_9121]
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
  choose N aux_sym_9056 hN using fun i : Fin 8 => sum_eq_of_linear_map_lem_4 X.aux_sym_5808 (aux_lem_14191 q w) up (Pi.single i 1)
  choose P _ hP using fun i : Fin 8 => sum_eq_of_linear_map_lem_4 (aux_lem_14191 q w) X.aux_sym_5808 down (Pi.single i 1)
  obtain ⟨Q, aux_sym_6863, hQ⟩ := sum_eq_of_linear_map_lem_4 (aux_lem_14191 q w) X.aux_sym_5808 down d
  have hN' (i a) : N i (aux_sym_152 a) = aux_sym_152 (ψ i a) := by
    rw [hN]
    simp [Pi.single_apply, -zsmul_eq_mul]
  have hP' (i a) : P i (aux_sym_152 a) = aux_sym_152 (φ i a) := by
    rw [hP]
    simp [Pi.single_apply, -zsmul_eq_mul]
  have hQ' (a) : Q (aux_sym_152 a) = aux_sym_152 ((∑ i, d i • φ i) a) := by
    rw [hQ]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  let ψ' (i : Fin 8) : Hom X Y := ⟨ψ i, (N i).toLinearMap, hN' i, (aux_sym_9056 i).1, fun a o => low _ fun j => by
    rw [aux_sym_2944]
    split_ifs
    exacts [o, zero_mem _], fun σ a a' e => hΦ σ _ _ fun j => by
      change X.action σ (φ j (ψ i a) : aux_sym_9092 (Fin g) ⧸ X.lattice) = (φ j (ψ i a') : aux_sym_9092 (Fin g) ⧸ X.lattice)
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
  refine ⟨Y, ψ', χ, i₀, fun i => ⟨fun x y => ?_, fun a o => ?_⟩, ⟨d, d₁, fun i x => ?_⟩, fun b => ?_, fun b => ?_⟩
  · refine aux_lem_32952.induction_on₂ (p := fun x y => sym (N i x) (N i y) = sym x y)
      (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => ?_) x y
    rw [hN', hN', aux_eq_lem_2617, aux_eq_lem_2617, ← isometry]
    simp [aux_sym_2944, apply_ite, ite_apply, aux_eq_lem_8131]
  · have m := aux_mem_lem_990 q.symm o
    change aux_sym_816 q.symm (aux_sym_816 q (T.symm (inj (m := fun _ : Fin 8 => Fin g) i a))) ∈ _ at m
    exact reflect i a (by rwa [show aux_sym_816 q.symm (aux_sym_816 q _) = _ from aux_eq_lem_9121 q.symm _] at m)
  · refine aux_lem_32952.induction_on (p := fun x => Q (N i x) = d i • x) x
      (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
    rw [hN', hQ']
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, aux_sym_2944, smul_ite, smul_zero]
    ext <;> simp [aux_sym_152]
  · exact ⟨fun i => φ i b, (sum b).symm⟩
  · refine ⟨fun i => P i b, aux_lem_32952.induction_on (p := fun x => x = ∑ i, N i (P i x)) b
      (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_⟩
    simp only [hP', hN']
    conv_lhs => rw [← sum a]
    ext <;> simp [aux_sym_152, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]

end AuxNs4304.AuxNs108
