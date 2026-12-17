import Proofs.Submodule.SubmoduleLinIndepLinearMapDefs2
import Proofs.Derivation.DerivationMatrixDetEq8
import Proofs.Derivation.DerivationAlgHomFinsetEq
import Proofs.LinearMap.LinearMapNnrealFinset

namespace aux_sym_5167.AuxNs6291.AuxNs105

open Module AuxNs253
open scoped Classical

set_option linter.unusedVariables false

section
variable {k F : Type} [Field k] [Field F] [Algebra k F] (X : Frame k F) {r : ℕ}

def aux_sym_7951 (n : ℤ) (P : aux_sym_9762 k F) (z : F) (e : ℕ → F) : Prop := ∀ j : ℕ, e j ∈ X.R n (Finsupp.single P ((j : ℤ) + 1)) ∧
  ((n = 1 ∧ j = 0 ∧ e j = 0) ∨ ∀ i, aux_decl_138 X n z P (aux_sym_6568 i) (e j) = if i = j then 1 else 0)

def derivationFinsetDef (n : ℤ) (a : Derivation ℤ F F) (D : Finset (aux_sym_9762 k F)) (z : aux_sym_9762 k F → F) (N : ℕ) (q : Fin r → F)
    (τ : k) : Prop := ∃ e, (∀ P ∈ D, aux_sym_7951 X n P (z P) (e P)) ∧ derivationFinsetDef_7 X n a D z N e q τ

variable [AuxNs699 k F]

theorem aux_eq_lem_14505 (cl : AuxNs2638) (co : algHomDef_52) (X : Frame k F) {P : aux_sym_9762 k F} {z : F} (hz : P.aux_sym_61 z = 1)
    (n i l : ℤ) : aux_decl_138 X n z P i (z ^ l * X.D z ^ n) = if i = l then 1 else 0 := by
  rw [aux_decl_138, mul_div_assoc, div_self (zpow_ne_zero n (X.aux_ne_zero_lem_598 cl.fld_124 cl.aux_sym_4124 cl.fld_949 P hz)),
    (co k F X P z hz).2.2.1, ← (algebraMap k F).map_one, (co k F X P z hz).2.2.2.1]
  simp only [sub_eq_zero]

theorem aux_exists_lem_423 (cl : AuxNs2638) (co : algHomDef_52) {P : aux_sym_9762 k F} {z : F} (hz : P.aux_sym_61 z = 1) : ∃ e, aux_sym_7951 X 1 P z e := by
  have : ∀ j : ℕ, ∃ f, f ∈ X.R 1 (Finsupp.single P (((j + 1 : ℕ) : ℤ) + 1)) ∧
      ∀ i, aux_decl_138 X 1 z P (aux_sym_6568 i) f = if i = j + 1 then 1 else 0 := fun j => by
    obtain ⟨f, f1, f2⟩ := (cl.aux_sym_982 k F X X.K {P} fun _ => z ^ aux_sym_6568 (j + 1) * X.D z ^ (1 : ℤ)).2 fun q hq => by
      obtain ⟨c, rfl⟩ := cl.fld_1799 k F q fun Q => by simpa using (aux_iff_lem_444 cl).1 hq Q
      have := aux_eq_lem_14505 cl co X hz 1 (-1) (aux_sym_6568 (j + 1))
      rw [if_neg (by rw [aux_sym_6568]; omega), aux_decl_138, zpow_one] at this
      rw [Finset.sum_singleton, mul_comm, (cl.fld_2548 k F X P _ 0 c).2, (co k F X P z hz).2.2.2.2.2.2.2.2.2,
        zpow_one, this, mul_zero]
    have h : ∀ l < 0, aux_decl_138 X 1 z P l f = if l = aux_sym_6568 (j + 1) then 1 else 0 := fun l hl => by
      have := (aux_iff_lem_1283 X co hz 1 0 _).1 (by simpa only [zero_sub, one_mul] using f1 P (by simp)) l hl
      rwa [← aux_eq_lem_6843 X co hz, map_sub, sub_eq_zero, aux_eq_lem_6843, aux_eq_lem_6843, aux_eq_lem_14505 cl co X hz] at this
    refine ⟨f, (aux_iff_lem_444 cl).2 fun Q => ?_, fun i => ?_⟩
    · by_cases c : Q = P
      · subst c
        refine (aux_iff_lem_1283 X co hz 1 _ _).2 fun l hl => ?_
        rw [Finsupp.single_eq_same] at hl
        rw [h l (by omega), if_neg (by rw [aux_sym_6568]; omega)]
      · simpa [Finsupp.single_eq_of_ne c] using f2 Q (by simpa using c)
    · rw [h _ (by rw [aux_sym_6568]; omega)]
      simp only [aux_sym_6568, neg_inj, add_left_inj, Nat.cast_inj]
  choose e e1 e2 using this
  refine ⟨fun j => j.casesOn 0 e, ?_⟩
  rintro (_ | j)
  exacts [⟨zero_mem _, Or.inl ⟨rfl, rfl, rfl⟩⟩, ⟨e1 j, Or.inr (e2 j)⟩]

theorem aux_eq_lem_3523 (cl : AuxNs2638) (co : algHomDef_52) {n : ℤ} {z : aux_sym_9762 k F → F} (hz : ∀ P : aux_sym_9762 k F, P.aux_sym_61 (z P) = 1)
    {P : aux_sym_9762 k F} {e : ℕ → F} (he : aux_sym_7951 X n P (z P) e) (j : ℕ) (Q : aux_sym_9762 k F) (i : ℕ) :
    aux_decl_138 X n (z Q) Q (aux_sym_6568 i) (e (j + 1)) = if P = Q ∧ j + 1 = i then 1 else 0 := by
  by_cases c : Q = P
  · simp [c, (he (j + 1)).2.resolve_left (by simp), eq_comm]
  · rw [if_neg fun h => c h.1.symm]
    exact (aux_iff_lem_1283 X co (hz Q) n 0 _).1 (by simpa [Finsupp.single_eq_of_ne c] using (aux_iff_lem_444 cl).1 (he (j + 1)).1 Q) _
      (by rw [aux_sym_6568]; omega)

theorem exists_of_derivation_submodule_lem (cl : AuxNs2638) (co : algHomDef_52) (la : derivationDef_52) (lo : derivationDef_15) {d : Derivation ℤ k k}
    {a : Derivation ℤ F F} {D : Finset (aux_sym_9762 k F)} {z : aux_sym_9762 k F → F} {N : ℕ} {e : aux_sym_9762 k F → ℕ → F}
    {q : Fin r → F} (ha : AuxNs1031 d a) (hp : AuxNs1001 a D z N) (he : ∀ P ∈ D, aux_sym_7951 X 1 P (z P) (e P))
    (hq : Submodule.span k (Set.range q) = X.R 1 0) : ∃ τ, derivationFinsetDef_7 X 1 a D z N e q τ := by
  have : ∀ i, ∃ m : Fin r → k, ∑ j, m j • q j = aux_decl_27 X 1 a (q i) -
      ∑ x ∈ D, ∑ j ∈ Finset.range N, aux_decl_138 X 1 (z x) x (aux_sym_6568 j) (aux_decl_27 X 1 a (q i)) • e x j := fun i => by
    have aux_sym_4062 : ∀ P : aux_sym_9762 k F, P.aux_decl_218 (0 - 1 * X.K P) (q i) := fun P => by
      simpa using (aux_iff_lem_444 cl).1 (hq.le (Submodule.subset_span ⟨i, rfl⟩)) P
    have off : ∀ (P : aux_sym_9762 k F) (c : aux_sym_9762 k F → ℕ → k), P.aux_decl_218 (0 - 1 * X.K P)
        (∑ x ∈ D.erase P, ∑ j ∈ Finset.range N, c x j • e x j) := fun P c =>
      P.sum_mem_of_finset_lem_38 cl.aux_sym_3120 _ _ _ fun x hx => P.sum_mem_of_finset_lem_38 cl.aux_sym_3120 _ _ _ fun j _ => aux_lem_20476 cl _ (by
        simpa [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hx).symm] using
          (aux_iff_lem_444 cl).1 (he x (Finset.mem_of_mem_erase hx) j).1 P)
    refine (Submodule.mem_span_range_iff_exists_fun k).1 (hq.ge ((aux_iff_lem_444 cl).2 fun P => ?_))
    by_cases c : P ∈ D
    · have aux_sym_7014 := (hp.1 P c).1
      have d0 := X.aux_ne_zero_lem_598 cl.fld_124 cl.aux_sym_4124 cl.fld_949 P aux_sym_7014
      have aux_sym_6612 : aux_decl_138 X 1 (z P) P (aux_sym_6568 0) (aux_decl_27 X 1 a (q i)) = 0 := by
        obtain ⟨a1, -, -, -, aux_sym_6135, aux_sym_1912, -, -, aux_sym_6807, -⟩ := co k F X P _ aux_sym_7014
        have h1 := (((lo k F X d _ (of_derivation_lem_272 (X := X) ha (-(a (z P) / X.D (z P))))).2 P _ aux_sym_7014).2.1
          (Or.inl (by simp [d0])) _).1 ((aux_sym_6807 1 0 _).1 (aux_sym_4062 P))
        rw [aux_decl_138, ((la k F X).2.2.2 d a ha).2 1 _ _ d0]
        generalize q i / X.D (z P) ^ (1 : ℤ) = h at h1
        rw [show a h + ((1 : ℤ) : F) * (X.D (a (z P)) / X.D (z P)) * h =
          (a + aux_sym_31 X (-(a (z P) / X.D (z P)))) h + X.D (a (z P) * h) / X.D (z P) by simp; ring, a1, aux_sym_1912,
          (aux_sym_6135 _ _).1 h1 _ (by decide)]
        simp [aux_sym_6568]
      rw [← Finset.add_sum_erase _ _ c, ← sub_sub]
      refine P.aux_sym_3675 cl.aux_sym_7194 cl.aux_sym_3120 ((aux_iff_lem_1283 X co aux_sym_7014 1 0 _).2 fun l hl => ?_) (off P _)
      obtain ⟨i', rfl⟩ : ∃ i', l = aux_sym_6568 i' := ⟨(-l - 1).toNat, by rw [aux_sym_6568]; omega⟩
      rw [← aux_eq_lem_6843 X co aux_sym_7014, map_sub, map_sum, Finset.sum_congr rfl
        (g := fun j => if i' = j then aux_decl_138 X 1 (z P) P (aux_sym_6568 j) (aux_decl_27 X 1 a (q i)) else 0) fun j _ => by
          rcases (he P c j).2 with ⟨-, rfl, -⟩ | h
          exacts [by simp [aux_sym_6612], by simp [aux_eq_lem_6843, h]], Finset.sum_ite_eq, aux_eq_lem_6843]
      split_ifs with h
      · exact sub_self _
      · rw [sub_zero]
        refine (aux_iff_lem_1283 X co aux_sym_7014 1 (-N) _).1 (P.aux_lem_27824 (by omega)
          ((((lo k F X d a ha).2 P _ aux_sym_7014).1 N (hp.1 P c).2 _ _ (aux_sym_4062 P)).2 1)) _ ?_
        rw [Finset.mem_range] at h
        rw [aux_sym_6568]
        omega
    · refine P.aux_sym_3675 cl.aux_sym_7194 cl.aux_sym_3120 ?_ (Finset.erase_eq_of_notMem c ▸ off P _)
      simpa using (((lo k F X d a ha).2 P _ (P.aux_eq_lem_12895 cl.fld_1474)).2.1 (hp.2 P c) _).2 1 (by simpa using aux_sym_4062 P)
  choose m hm using this
  exact ⟨_, Matrix.of m, fun i => eq_add_of_sub_eq (hm i).symm, rfl⟩

end

def finsetDef_218 : Prop := aux_sym_9420 fun k F _ _ _ _ X => ∀ f (D : Finset (aux_sym_9762 k F)) z N, D.Nonempty →
  AuxNs1001 (aux_sym_31 X f) D z N → ∃ σ : k, ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F) τ, submoduleLinIndepDef k q (X.R n 0) →
    derivationFinsetDef X n (aux_sym_31 X f) D z N q τ → τ = (auxDef_1844 n : k) * σ

def derivationFinsetDef_3 : Prop := aux_sym_9420 fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D D' : Finset (aux_sym_9762 k F)) z z'
  (N N' : ℕ), AuxNs1031 d a → AuxNs1001 a D z N → D ⊆ D' → N < N' → (∀ P ∈ D, z' P = z P) → (∀ P ∈ D', P.aux_sym_61 (z' P) = 1) →
    AuxNs1001 a D' z' N' ∧ ∀ n (e e' : aux_sym_9762 k F → ℕ → F) (r : ℕ) (q : Fin r → F) τ, (∀ P ∈ D, e' P = e P) →
      (∀ P ∈ D', aux_sym_7951 X n P (z' P) (e' P)) → (∀ i, q i ∈ X.R n 0) → derivationFinsetDef_7 X n a D z N e q τ →
        derivationFinsetDef_7 X n a D' z' N' e' q τ

def derivationFinsetDef_2 : Prop := aux_sym_9420 fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) (u : k) a a'
  (D D' : Finset (aux_sym_9762 k F)) z z' N N', AuxNs1031 d a → AuxNs1031 (u • d) a' → AuxNs1001 a D z N → AuxNs1001 a' D' z' N' →
    Disjoint D D' → D'.Nonempty → ∃ σ : k, ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F) τ τ', submoduleLinIndepDef k q (X.R n 0) →
      derivationFinsetDef X n a D z N q τ → derivationFinsetDef X n a' D' z' N' q τ' → τ' = u * τ + (auxDef_1844 n : k) * σ

def derivationMatrixDetDef_11 : Prop := aux_sym_9420 fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D : Finset (aux_sym_9762 k F)) z N n
  (r : ℕ) (q : Fin r → F) (g : Matrix (Fin r) (Fin r) k) τ, AuxNs1031 d a → (∀ P ∈ D, P.aux_sym_61 (z P) = 1) →
    (∀ i, q i ∈ X.R n 0) → g.det ≠ 0 → derivationFinsetDef X n a D z N q τ →
      derivationFinsetDef X n a D z N (fun i => ∑ j, g i j • q j) (τ + d g.det / g.det)

open DerivationMatrixNs4 in
theorem aux_lem_4747 : AuxNs2638 → algHomDef_52 → matrixDetDef_28 → derivationMatrixDetDef_11 := by
  intro _ hC aux_sym_5952 k F _ _ _ _ X d a D z N n r q g τ hl hz hq hg hH
  obtain ⟨e, he, m, aux_sym_10077, hτ⟩ := hH
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
  refine ⟨e, he, (g * m + g.map d) * g⁻¹, fun i => ?_, ?_⟩
  · beta_reduce at aux_sym_10077 ⊢
    have hc : ∀ x ∈ D, ∀ j : ℕ, aux_decl_138 X n (z x) x (aux_sym_6568 j) (aux_decl_27 X n a (∑ l, g i l • q l)) =
        ∑ l, g i l * aux_decl_138 X n (z x) x (aux_sym_6568 j) (aux_decl_27 X n a (q l)) := by
      intro x hx j
      obtain ⟨L, hL⟩ := linear_map_eq_lem_56 hC X x (hz x hx) n (aux_sym_6568 j)
      have h0 : ∀ l, L (q l) = 0 := fun l => (hL _).symm.trans (aux_eq_zero_lem_1046 hC X x (hz x hx) n j (hq l))
      simp only [hL, sum_eq_of_derivation_lem X n hl, map_sum, map_add, map_smul, h0, smul_eq_mul, mul_zero, add_zero]
    have hp : ∑ x ∈ D, ∑ j ∈ Finset.range N, aux_decl_138 X n (z x) x (aux_sym_6568 j) (aux_decl_27 X n a (∑ l, g i l • q l)) • e x j =
        ∑ l, g i l • ∑ x ∈ D, ∑ j ∈ Finset.range N, aux_decl_138 X n (z x) x (aux_sym_6568 j) (aux_decl_27 X n a (q l)) • e x j := by
      rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun j _ => by rw [hc x hx j, Finset.sum_smul]]
      simp only [Finset.smul_sum, smul_smul]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
    have hr : ∑ l, g i l • aux_decl_27 X n a (q l) = ∑ l, g i l • (∑ j, m l j • q j +
        ∑ x ∈ D, ∑ j ∈ Finset.range N, aux_decl_138 X n (z x) x (aux_sym_6568 j) (aux_decl_27 X n a (q l)) • e x j) :=
      Finset.sum_congr rfl fun l _ => congrArg _ (aux_sym_10077 l)
    rw [hp, sum_eq_lem_737, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, sum_eq_of_derivation_lem X n hl]
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, Matrix.map_apply]
    rw [← sum_eq_lem_737 g m, hr]
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  · rw [hτ, Matrix.add_mul, Matrix.trace_add, aux_sym_5952 k d r g hg, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    ring

open DerivationAlgHomNs2 in
theorem aux_lem_7980 : AuxNs2638 → algHomDef_52 → derivationDef_15 → derivationFinsetDef_3 := by
  intro hL hC hO k F _ _ _ _ X d a D D' z z' N N' hlift aux_sym_10215 hsub hN hz hz'
  have hnew : ∀ P ∈ D', P ∉ D → P.aux_decl_218 0 (a (z' P)) := by
    intro P hP h_step_49761
    have hp := P.aux_eq_lem_12895 hL.fld_1474
    refine (((hO k F X d a hlift).2 P P.aux_sym_350 hp).2.1 (aux_sym_10215.2 P h_step_49761) (z' P)).1 (Or.inr ?_)
    rw [hz' P hP]
    norm_num
  refine ⟨⟨fun P hP => ⟨hz' P hP, ?_⟩, fun P hP => aux_sym_10215.2 P fun h => hP (hsub h)⟩, ?_⟩
  · by_cases h_step_49761 : P ∈ D
    · rw [hz P h_step_49761]
      exact P.aux_lem_27824 (by omega) (aux_sym_10215.1 P h_step_49761).2
    · exact P.aux_lem_27824 (by omega) (hnew P hP h_step_49761)
  intro n e e' r q τ he hpe hq hτ
  have hV : ∀ P ∈ D', ∀ f, P.aux_decl_218 (-(n * X.K P)) f → ∀ l < -((if P ∈ D then N else 0 : ℕ) : ℤ),
      aux_decl_138 X n (z' P) P l (aux_decl_27 X n a f) = 0 := by
    intro P hP f hf l hl
    obtain ⟨-, -, -, -, aux_sym_1561, -, -, -, aux_sym_2075, -⟩ := hC k F X P (z' P) (hz' P hP)
    obtain ⟨h1, h2, -, -⟩ := (hO k F X d a hlift).2 P (z' P) (hz' P hP)
    by_cases h_step_49761 : P ∈ D
    · simp only [h_step_49761, ↓reduceIte] at hl
      exact aux_eq_zero_lem_625 X aux_sym_1561 aux_sym_2075 ((h1 N (by rw [hz P h_step_49761]; exact (aux_sym_10215.1 P h_step_49761).2) _ f hf).2 n) hl
    · simp only [h_step_49761, ↓reduceIte, Nat.cast_zero] at hl
      exact aux_eq_zero_lem_625 X aux_sym_1561 aux_sym_2075 (M := 0) (by rw [sub_zero]; exact (h2 (hnew P hP h_step_49761) f).2 n hf) hl
  have hW : ∀ P ∈ D', ∀ j : ℕ, (if P ∈ D then N else 0) ≤ j →
      aux_decl_138 X n (z' P) P (aux_sym_6568 j) (aux_decl_27 X n a (e' P j)) - P.aux_decl_4 (z' P) 1 (a (z' P)) * ((aux_sym_6568 j + n : ℤ) : k) = 0 := by
    intro P hP j hj
    obtain ⟨aux_sym_1264, -, hshift, hconst, aux_sym_1561, -, -, -, aux_sym_2075, -⟩ := hC k F X P (z' P) (hz' P hP)
    have hDz := X.aux_ne_zero_lem_598 hL.fld_124 hL.aux_sym_4124 hL.fld_949 P (hz' P hP)
    rcases (hpe P hP j).2 with ⟨rfl, rfl, h0⟩ | h0
    · simp [h0, aux_decl_27, aux_sym_6568, ← aux_eq_lem_6843 X hC (hz' P hP)]
    have hreg := of_alg_hom_lem_86 X (n := n) aux_sym_1264 hshift hconst aux_sym_1561 aux_sym_2075 hDz
      (e := fun l => if l = j then e' P j else z' P ^ aux_sym_6568 l * X.D (z' P) ^ n) (fun i l => by
        by_cases c : l = j
        · simp [c, h0]
        · simp only [if_neg c, aux_eq_lem_14505 hL hC X (hz' P hP), aux_sym_6568, neg_inj, add_left_inj, Nat.cast_inj]) j
    simp only [if_true] at hreg
    have hsplit : e' P j = (e' P j - z' P ^ aux_sym_6568 j * X.D (z' P) ^ n) + z' P ^ aux_sym_6568 j * X.D (z' P) ^ n := by ring
    rw [hsplit, DerivationAlgHomNs2.eq_of_derivation_lem_6, aux_sym_6608 X aux_sym_1264, hV P hP _ hreg _ ?_,
      ((hO k F X d a hlift).2 P (z' P) (hz' P hP)).2.2.2 n (aux_sym_6568 j) (aux_sym_6568 j)]
    · simp
    · unfold aux_sym_6568
      split_ifs at hj ⊢ <;> omega
  have hqr : ∀ (i : Fin r) (P : aux_sym_9762 k F), P.aux_decl_218 (-(n * X.K P)) (q i) := fun i P => by
    have h := (hL.aux_sym_3971 k F (n • X.K + 0) (q i)).1 (hq i) P
    simpa [Finsupp.smul_apply] using h
  have hrange : Finset.range N ⊆ Finset.range N' := fun j hj =>
    Finset.mem_range.2 ((Finset.mem_range.1 hj).trans_le hN.le)
  obtain ⟨m, hm1, aux_sym_3668⟩ := hτ
  unfold derivationFinsetDef_7 matrixTraceFinsetDef
  beta_reduce at hm1 aux_sym_3668 ⊢
  refine ⟨m, fun i => (hm1 i).trans ?_, aux_sym_3668.trans ?_⟩
  · congr 1
    calc ∑ x ∈ D, ∑ j ∈ Finset.range N, aux_decl_138 X n (z x) x (aux_sym_6568 j) (aux_decl_27 X n a (q i)) • e x j
        = ∑ x ∈ D, ∑ j ∈ Finset.range N, aux_decl_138 X n (z' x) x (aux_sym_6568 j) (aux_decl_27 X n a (q i)) • e' x j :=
          Finset.sum_congr rfl fun x hx => by rw [hz x hx, he x hx]
      _ = ∑ x ∈ D, ∑ j ∈ Finset.range N', aux_decl_138 X n (z' x) x (aux_sym_6568 j) (aux_decl_27 X n a (q i)) • e' x j :=
          Finset.sum_congr rfl fun x hx => Finset.sum_subset hrange  fun j _ h_step_29609 => by
            rw [hV x (hsub hx) _ (hqr i x) _ (by simp only [hx, ↓reduceIte]; simp at h_step_29609; unfold aux_sym_6568; omega),
              zero_smul]
      _ = _ := Finset.sum_subset hsub fun x hx hxD => Finset.sum_eq_zero fun j _ => by
            rw [hV x hx _ (hqr i x) _ (by simp only [hxD, ↓reduceIte, Nat.cast_zero]; unfold aux_sym_6568; omega), zero_smul]
  · congr 1
    calc ∑ x ∈ D, ∑ j ∈ Finset.range N, (aux_decl_138 X n (z x) x (aux_sym_6568 j) (aux_decl_27 X n a (e x j)) -
          x.aux_decl_4 (z x) 1 (a (z x)) * ((aux_sym_6568 j + n : ℤ) : k))
        = ∑ x ∈ D, ∑ j ∈ Finset.range N, (aux_decl_138 X n (z' x) x (aux_sym_6568 j) (aux_decl_27 X n a (e' x j)) -
          x.aux_decl_4 (z' x) 1 (a (z' x)) * ((aux_sym_6568 j + n : ℤ) : k)) :=
          Finset.sum_congr rfl fun x hx => by rw [hz x hx, he x hx]
      _ = ∑ x ∈ D, ∑ j ∈ Finset.range N', (aux_decl_138 X n (z' x) x (aux_sym_6568 j) (aux_decl_27 X n a (e' x j)) -
          x.aux_decl_4 (z' x) 1 (a (z' x)) * ((aux_sym_6568 j + n : ℤ) : k)) :=
          Finset.sum_congr rfl fun x hx => Finset.sum_subset hrange  fun j _ h_step_29609 =>
            hW x (hsub hx) j (by simp only [hx, ↓reduceIte]; simpa using h_step_29609)
      _ = _ := Finset.sum_subset hsub fun x hx hxD => Finset.sum_eq_zero fun j _ =>
            hW x hx j (by simp only [hxD, ↓reduceIte]; omega)

theorem aux_lem_8930 : AuxNs2638 → algHomDef_52 → derivationDef_52 → derivationFinsetDef_3 → finsetDef_218 → derivationFinsetDef_2 := by
  intro cl co la en aux_sym_3836 k F _ _ _ _ X d u a a' D D' z z' N N' ha ha' hp hp' hd aux_sym_8036
  have nm : ∀ P ∈ D', P ∉ D := fun P h => Finset.disjoint_right.1 hd h
  have hz : ∀ P ∈ D ∪ D', P.aux_sym_61 (if P ∈ D then z P else z' P) = 1 := fun P hP => by
    split_ifs with h
    exacts [(hp.1 P h).1, (hp'.1 P (by simpa [h] using hP)).1]
  obtain ⟨p1, e1⟩ := en k F X d a D (D ∪ D') z _ N (N + N' + 1) ha hp Finset.subset_union_left (by omega)
    (fun P h => if_pos h) hz
  obtain ⟨p2, e2⟩ := en k F X _ a' D' (D ∪ D') z' _ N' (N + N' + 1) ha' hp' Finset.subset_union_right (by omega)
    (fun P h => if_neg (nm P h)) hz
  obtain ⟨f, hf⟩ : ∃ f, aux_sym_31 X f = a' + algebraMap k F (-u) • a := ⟨_, by
    rw [map_neg, neg_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq']
    exact (((la k F X).2.2.2 _ _ (aux_lem_128 ha u)).1 a' ha').symm⟩
  obtain ⟨σ, hσ⟩ := aux_sym_3836 k F X f _ _ _ (aux_sym_8036.mono Finset.subset_union_right) (hf ▸ p2.add cl (p1.smul cl _))
  refine ⟨σ, fun n hn r q τ τ' hq ⟨e, he, h⟩ ⟨e', aux_sym_7719, h'⟩ => ?_⟩
  have aux_sym_6979 : ∀ P ∈ D ∪ D', aux_sym_7951 X n P (if P ∈ D then z P else z' P) (if P ∈ D then e P else e' P) := fun P hP => by
    split_ifs with c
    exacts [he P c, aux_sym_7719 P (by simpa [c] using hP)]
  have aux_sym_7848 : ∀ i, q i ∈ X.R n 0 := fun i => hq.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨m, m1, aux_sym_1112⟩ := e1 n e _ r q τ (fun P h => if_pos h) aux_sym_6979 aux_sym_7848 h
  obtain ⟨m', h_step_11073, h_step_52644⟩ := e2 n e' _ r q τ' (fun P h => if_neg (nm P h)) aux_sym_6979 aux_sym_7848 h'
  have ap : ∀ g, aux_sym_31 X f g = a' g + (-u) • a g := fun g => by rw [hf, Algebra.smul_def]; rfl
  have li : ∀ g, aux_decl_27 X n (aux_sym_31 X f) g = aux_decl_27 X n a' g + (-u) • aux_decl_27 X n a g := fun g => by
    simp only [aux_decl_27, ap, map_add, X.D.map_smul, smul_add, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    ring
  have lc : ∀ P ∈ D ∪ D', ∀ i g, aux_decl_138 X n (if P ∈ D then z P else z' P) P i (aux_decl_27 X n (aux_sym_31 X f) g) = _ :=
    fun P hP i g => by rw [li, ← aux_eq_lem_6843 X co (hz P hP), map_add, map_smul, aux_eq_lem_6843, aux_eq_lem_6843, smul_eq_mul]
  refine eq_add_of_sub_eq' (Eq.trans (by ring) (hσ n hn r q (τ' + -u * τ) hq ⟨_, aux_sym_6979, m' + (-u) • m, fun i => ?_, ?_⟩))
  · simp only []
    rw [Finset.sum_congr (s₁ := D ∪ D') rfl fun P hP => Finset.sum_congr rfl fun j _ => by rw [lc P hP], li]
    refine (congrArg₂ (fun x y => x + (-u) • y) (h_step_11073 i) (m1 i)).trans ?_
    simp only [smul_add, Finset.smul_sum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib]
    abel
  · rw [aux_sym_1112, h_step_52644, Matrix.trace_add, Matrix.trace_smul, mul_add, add_add_add_comm, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun P hP => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only []
    rw [lc P hP, ap, (co k F X P _ (hz P hP)).1, (co k F X P _ (hz P hP)).2.1]
    ring

theorem aux_lem_12368 (fl : matrixTraceSubmoduleDef_3) (aux_sym_3452 : finsetSumDef_20) (cc : auxDef_266) (wi : AuxNs265) :
    AuxNs2638 → algHomDef_52 → derivationDef_52 → auxDef_11051 → auxDef_10064 → finsetDef_218 := by
  intro cl co la aux_sym_4032 cs k F _ _ _ hc X f D z N ⟨Q, hQ⟩ hp
  have := hc.fld_2218
  obtain ⟨z', hz', hD, hD'⟩ : ∃ z' : aux_sym_9762 k F → F, (∀ P : aux_sym_9762 k F, P.aux_sym_61 (z' P) = 1) ∧ (∀ P ∈ D, z' P = z P) ∧
      ∀ P ∉ D, z' P = P.aux_sym_350 := by
    refine ⟨fun P => if P ∈ D then z P else P.aux_sym_350, fun P => ?_, fun P h => if_pos h, fun P h => if_neg h⟩
    by_cases h : P ∈ D
    · simpa [h] using (hp.1 P h).1
    · simpa [h] using P.aux_eq_lem_12895 cl.fld_1474
  let α : F → aux_sym_9762 k F → ℤ → k := fun g P i => P.aux_decl_4 (z' P) i (g * X.D (z' P))
  refine ⟨(aux_sym_7843 (α 1) (α (X.x * f)) + aux_sym_7843 (α f) (α X.x)) / 12, fun n hn r q τ hq ⟨e, he, m, hm, hτ⟩ => ?_⟩
  obtain ⟨Y, hY, hG, ap, hT⟩ := cs k F X n z' hz'
  choose T hT aux_sym_4960 using hT
  have sp : T f + T f = T 1 * T (X.x * f) - T (X.x * f) * T 1 + (T f * T X.x - T X.x * T f) :=
    LinearMap.ext fun g => by simpa [hT] using LinearMapNnrealNs.split la X n f g
  have aux_sym_5344 : ∀ P i, i < (if P ∈ D.image id then 1 - (N : ℤ) else 0) → α f P i = 0 := fun P i hi => by
    refine ((co k F X P _ (hz' P)).2.2.2.2.1 _ _).1 ?_ i hi
    by_cases h : P ∈ D
    · simpa [h, hD P h] using (hp.1 P h).2
    · simpa [h, hD' P h] using hp.2 P h
  have ta : matrixTraceFinsetDef (fun x i => Y.c (id x) i) (T f) n (fun x => α f (id x) 1) D N e q τ := by
    refine ⟨m, fun i => ?_, hτ.trans (congrArg _ (Finset.sum_congr rfl fun x hx => by simp [hY, hD x hx, hT, α]))⟩
    rw [hT]
    exact (hm i).trans (congrArg _ (Finset.sum_congr rfl fun x hx => by simp [hY, hD x hx]))
  have ap' : ∀ v : aux_sym_9762 k F × ℕ →₀ k, ∃ g, ∀ y : aux_sym_9762 k F × ℕ, y.1 ∉ D.image id → Y.aux_sym_5331 g y = v y := fun v =>
    (ap Q v).imp fun g hg y hy => hg y fun h => hy (by simp [h, hQ])
  have sq : ∀ g, g ∈ Submodule.span k (Set.range q) ↔ ∀ P, Y.G P 0 g := fun g => by simp [hq.2, aux_iff_lem_444 cl, hG]
  rcases hn.eq_or_lt with rfl | hn'
  · have aux_sym_9551 : ∀ P e, aux_sym_7951 X 1 P (z' P) e → ∀ j, Y.aux_sym_5331 (e (j + 1)) = Finsupp.single (P, j + 1) 1 := fun P e he j =>
      Finsupp.ext fun y => by simp [aux_sym_10109.aux_eq_lem_10422, hY, aux_eq_lem_3523 X cl co hz' he, Finsupp.single_apply, Prod.ext_iff]
    have := eq_of_finset_lem_60 fl aux_sym_3452 cc wi ⟨fun _ _ _ _ h => h, hq.1, fun g hg => (sq g).2 fun P l hl => by
        rw [← show aux_sym_6568 (-l - 1).toNat = l by rw [aux_sym_6568]; omega]
        exact DFunLike.congr_fun hg (P, _),
      fun i P j => (sq _).1 (Submodule.subset_span ⟨i, rfl⟩) P _ (by rw [aux_sym_6568]; omega),
      fun P j => (aux_exists_lem_423 X cl co (hz' P)).elim fun e he => ⟨_, aux_sym_9551 P e he j⟩,
      fun x hx => aux_sym_9551 x _ (hD x hx ▸ he x hx), ap'⟩ (aux_sym_4960 f) (aux_sym_4960 1) (aux_sym_4960 X.x) (aux_sym_4960 (X.x * f)) sp aux_sym_5344 ta
    rw [show auxDef_1844 1 = 1 from rfl, Int.cast_one]
    linear_combination this / 12
  have := aux_sym_4032 k F _ _ Y n ∅ ⊤ id D e r q _ _ _ _ _ _ _ _ N τ ⟨hn, fun _ _ _ _ h => h, by simp, by simp, by simp, hq.1,
    fun g => by simp [sq], fun x hx j => ⟨trivial, fun P _ i => ?_⟩, ap'⟩
    (aux_sym_4960 f) (aux_sym_4960 1) (aux_sym_4960 X.x) (aux_sym_4960 (X.x * f)) sp (fun P i hi => aux_sym_5344 P i (by simpa using hi)) ta
  · simp only [Finset.sum_empty, mul_zero, add_zero] at this
    linear_combination this / 12
  · by_cases h : P = x
    · simp [h, hY, hD x hx, (he x hx j).2.resolve_left fun c => hn'.ne' c.1]
    · rw [if_neg fun c => h c.1]
      exact (hG P 0 _).2 (by simpa [Finsupp.single_eq_of_ne h] using (aux_iff_lem_444 cl).1 (he x hx j).1 P) _
        (by rw [aux_sym_6568]; omega)

end aux_sym_5167.AuxNs6291.AuxNs105
