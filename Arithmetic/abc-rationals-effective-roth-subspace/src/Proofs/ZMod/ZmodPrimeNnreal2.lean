module
public import Proofs.Measure.MeasureZmodPrime47
public import Proofs.Finset.NnrealFinsetCardEq2

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W}
namespace aux_sym_10109
variable (S : aux_sym_10109 D)

def aux_sym_215 (γ : ℝ → ℝ≥0) (n : ℕ) (a : Fin n → ℝ≥0) : aux_sym_6687 W n := fun E =>
  aux_sym_4518 Finset.univ fun j : Fin n => a j • S.G γ n (j + 1) E

variable {γ γ' : ℝ → ℝ≥0} {n : ℕ} {lam : ℝ≥0} {E : aux_sym_1797 → ZMod (p ^ n)}

theorem aux_lem_1866 (γ : ℝ → ℝ≥0) (E : aux_sym_1797 → ZMod (p ^ n)) : S.aux_sym_215 γ n 0 E = 0 :=
  aux_eq_zero_lem_1626 fun _ _ => aux_sym_10020.nnreal_eq_zero_lem_2 _

theorem aux_eq_lem_5270 (γ : ℝ → ℝ≥0) (t : ℝ≥0) (a : Fin n → ℝ≥0) (E : aux_sym_1797 → ZMod (p ^ n)) :
    S.aux_sym_215 γ n (t • a) E = t • S.aux_sym_215 γ n a E := by
  rw [aux_sym_215, aux_sym_215, aux_sym_670]
  exact aux_eq_lem_11186 fun j _ => mul_smul _ _ _

theorem aux_lem_6546 (hγ : aux_sym_8188 p γ) {j : ℕ} (hj : j ≤ n) (E : aux_sym_1797 → ZMod (p ^ n)) : Cone (S.aux_sym_1281 n E) (S.G γ n j E) :=
  .gen (.inl ⟨γ, j, hγ, hj, rfl⟩)

theorem aux_lem_6181 (hγ : aux_sym_8188 p γ) (t : ℝ≥0) (j : Fin n) (E : aux_sym_1797 → ZMod (p ^ n)) :
    Cone (S.aux_sym_1281 n E) (t • S.G γ n (j + 1) E) := .smul t (S.aux_lem_6546 hγ j.2 E)

theorem aux_lem_533 (E : aux_sym_1797 → ZMod (p ^ n)) : Cone (S.aux_sym_1281 n E) (aux_sym_9505 W E) := .gen (.inr (.inr rfl))

variable [W.IsDense]

theorem aux_sym_1865 (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 E) (a : Fin n → ℝ≥0) : Cone (S.aux_sym_1281 n E) (S.aux_sym_215 γ n a E) :=
  (S.aux_lem_5543 hE).1.aux_mem_lem_868 fun j _ => S.aux_lem_6181 hγ (a j) j E

theorem eq_of_nnreal_lem_528 (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 E) (a b : Fin n → ℝ≥0) :
    S.aux_sym_215 γ n (a + b) E = S.aux_sym_215 γ n a E ⊞₂ S.aux_sym_215 γ n b E := by
  rw [aux_sym_215, aux_sym_215, aux_sym_215, ← (S.aux_lem_5543 hE).1.aux_sym_8544 (fun j _ => S.aux_lem_6181 hγ (a j) j E)
    fun j _ => S.aux_lem_6181 hγ (b j) j E]
  exact aux_eq_lem_11186 fun j _ => (aux_sym_2792 _ _ _).symm

theorem eq_of_nnreal_lem_56 (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 E) {a : Fin n → ℝ≥0} (j : Fin n) (ha : ∀ j' ≠ j, a j' = 0) :
    S.aux_sym_215 γ n a E = a j • S.G γ n (j + 1) E :=
  (S.aux_lem_5543 hE).1.aux_eq_lem_3505 (Finset.mem_univ j) (S.aux_lem_6181 hγ (a j) j E) fun j' _ e => by
    rw [ha j' e, aux_sym_10020.nnreal_eq_zero_lem_2]

theorem sum_of_nnreal_lem_3 (hγ : aux_sym_8188 p γ) (hγ' : aux_sym_8188 p γ') (hE : AuxNs2909 E) (a b : Fin n → ℝ≥0) :
    aux_sym_6129 (S.aux_sym_215 γ n a E) (S.aux_sym_215 γ' n b E) =
      ∑ j : Fin n, ∑ j' : Fin n, (a j : ℝ) * ((min (j : ℕ) j' + 1) * integralPrimeNnrealDef p γ γ') * b j' := by
  rw [aux_sym_215, aux_sym_215, (S.aux_lem_5543 hE).1.sum_eq_lem_423 (fun j _ => S.aux_lem_6181 hγ (a j) j E)
    fun j _ => S.aux_lem_6181 hγ' (b j) j E]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [aux_sym_1725, eq_of_nnreal_lem_359, S.gram γ γ' n _ _ E hγ hγ' j.2 j'.2 hE, Nat.succ_min_succ]
  push_cast
  ring

theorem eq_of_nnreal_lem_144 (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 E) (a : Fin n → ℝ≥0) :
    aux_sym_6129 (S.aux_sym_215 γ n a E) (aux_sym_9505 W E) = AuxNs1028.aux_sym_127 n (integralPrimeNnrealDef_3 p γ) a := by
  rw [aux_sym_876, aux_sym_215, (S.aux_lem_5543 hE).1.sum_lem_175 (S.aux_lem_533 E) fun j _ => S.aux_lem_6181 hγ (a j) j E, AuxNs1028.aux_sym_127]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eq_of_nnreal_lem_359, S.aux_sym_3703 hγ j.2 hE]
  push_cast
  ring

theorem of_nnreal_lem_257 (hγ : aux_sym_8188 p γ) (a : Fin n → ℝ≥0) : AuxStruct273 (S.aux_sym_215 γ n a) where
  eqv g E hE := by
    rw [aux_sym_215, eq_of_finset_lem_52]
    exact aux_eq_lem_11186 fun j _ => by rw [smul_comm, (S.aux_sym_10068 hγ j.2).eqv g E hE]
  aux_sym_3123 E hE := ((S.aux_lem_5543 hE).2 _ (S.aux_sym_1865 hγ hE a)).1

theorem eq_of_zmod_nnreal_lem_14 (hγ : aux_sym_8188 p γ) (a : Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : AuxNs2909 E) :
    S.aux_sym_215 γ n a (fun ω => β * E ω) = S.aux_sym_215 γ n a E :=
  aux_eq_lem_11186 fun j _ => by rw [S.aux_sym_2542 hγ j.2 β hE]

private theorem aux_eq_lem_11881 {E E' : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.aux_sym_1281 n E) x) (hx' : Cone (S.aux_sym_1281 n E) x') (hy : Cone (S.aux_sym_1281 n E') y)
    (hy' : Cone (S.aux_sym_1281 n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := aux_sym_3104.1 hE
  have sub := (S.aux_lem_5543 h₁).2
  have sub' := (S.aux_lem_5543 h₂).2
  exact (dist_eq_lem_155 ind (sub _ hx).1 (sub _ hx').1 (sub _ (hx.box hx')).1 (sub _ hx).2 (sub _ hx').2
    (sub' _ hy).2 (sub' _ hy').2).2.2.symm

private theorem aux_sym_9039 (hγ : aux_sym_8188 p γ) {χ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : AuxNs4970.AuxStruct242 χ (S.aux_sym_215 γ n a) (S.aux_sym_215 γ n b)) (s' : AuxNs4970.AuxStruct242 χ (S.aux_sym_215 γ n a') (S.aux_sym_215 γ n b')) :
    AuxNs4970.AuxStruct242 χ (S.aux_sym_215 γ n (a + a')) (S.aux_sym_215 γ n (b + b')) := fun E E' hE => by
  have h_step_42058 := AuxNs4970.of_zmod_lem_22 hE χ
  obtain ⟨h₁, h₂, -⟩ := aux_sym_3104.1 hE
  have h₃ := (aux_sym_3104.1 h_step_42058).1
  have m := fun {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) => S.aux_sym_1865 hγ hE
  rw [S.eq_of_nnreal_lem_528 hγ h₃, S.eq_of_nnreal_lem_528 hγ h₁, S.eq_of_nnreal_lem_528 hγ h₂, S.aux_eq_lem_11881 h_step_42058 (m h₃ _) (m h₃ _) (m h₂ _) (m h₂ _),
    S.aux_eq_lem_11881 hE (m h₁ _) (m h₁ _) (m h₂ _) (m h₂ _), s E E' hE, s' E E' hE]

theorem of_zmod_nnreal_lem_51 (hγ : aux_sym_8188 p γ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0} (hab : ∀ m, AuxNs1028.aux_sym_5807 a m ≤ AuxNs1028.aux_sym_5807 b m) :
    AuxNs4970.AuxStruct242 χ (S.aux_sym_215 γ n a) (S.aux_sym_215 γ n b) := by
  have single : ∀ (j : Fin n) t E, AuxNs2909 E →
      S.aux_sym_215 γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E = t • S.G γ n (j + 1) E :=
    fun j t E hE => by rw [S.eq_of_nnreal_lem_56 hγ hE j fun _ e => by simp [e], Pi.single_eq_same]
  refine AuxNs4970.of_nnreal_lem_295 (ι := Unit) 0
    (P := fun A B => AuxNs4970.AuxStruct242 χ (S.aux_sym_215 γ n fun k => A ((), k)) (S.aux_sym_215 γ n fun k => B ((), k)))
    (fun A B A' B' s s' => S.aux_sym_9039 hγ s s') (fun B E E' _ => ?_) (fun _ _ _ hj => absurd hj (Nat.not_lt_zero _))
    (fun _ j j' t hj => ?_) (A := fun q => a q.2) (B := fun q => b q.2) fun _ m => hab m
  · exact congrArg (· ⊞₂ _) ((S.aux_lem_1866 γ _).trans (S.aux_lem_1866 γ _).symm)
  · have gen := (S.sh γ n (j + 1) (j' + 1) 0 hγ j.2 j'.2 (by simpa using hj)).mul χ
    rw [Fin.val_zero, pow_zero, one_mul] at gen
    exact (gen.smul t).congr (single j t) (single j' t)

theorem sum_of_nnreal_lem_4 (hγ : aux_sym_8188 p γ) (le : ∀ μ, γ μ ≤ lam) (a : Fin n → ℝ≥0) :
    Le (S.aux_sym_215 γ n a) fun E => (lam * ∑ j, a j) • aux_sym_9505 W E := by
  cases n with
  | zero => exact fun E E' _ => by simp [aux_sym_215]
  | succ m =>
    have top : AuxNs4970.AuxStruct242 1 (S.aux_sym_215 γ (m + 1) a) fun E => (∑ j, a j) • S.G γ (m + 1) (m + 1) E := by
      refine (S.of_zmod_nnreal_lem_51 hγ 1 (b := Pi.single (Fin.last m) (∑ j, a j)) fun k => ?_).congr (fun _ _ => rfl)
        fun E hE => by rw [S.eq_of_nnreal_lem_56 hγ hE (Fin.last m) fun _ e => by simp [e], Pi.single_eq_same, Fin.val_last]
      refine le_of_le_of_eq ?_ (Finset.sum_eq_single (Fin.last m) (fun j _ e => by simp [e]) (by simp)).symm
      rw [Pi.single_eq_same, Fin.val_last]
      split_ifs with hk
      · exact Finset.sum_le_sum fun j _ => by split_ifs <;> simp
      · exact (Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hk (h.trans j.is_le)).le
    have aux_sym_2841 := S.aux_sym_10068 hγ (le_refl (m + 1))
    have mid : AuxStruct273 fun E => (∑ j, a j) • S.G γ (m + 1) (m + 1) E :=
      ⟨fun g E hE => by rw [smul_comm, aux_sym_2841.eqv g E hE], fun E hE => (aux_sym_2841.aux_sym_3123 E hE).smul _⟩
    have last := (S.aux_sym_9613 hγ le (le_refl (m + 1))).smul (∑ j, a j)
    simp only [smul_smul, mul_comm (∑ j, a j)] at last
    exact (AuxNs4970.aux_iff_lem_1824.1 top).trans (S.of_nnreal_lem_257 hγ a).eqv mid
      (fun g E hE => by rw [smul_comm, aux_lem_13833 g E hE]) last

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem aux_lem_30232 (hγ : aux_sym_8188 p γ) (j i : ℕ) : aux_sym_5666 p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, AuxNs4970.aux_lem_25878]

include S in
private theorem aux_lem_11699 (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 E) {j j' : ℕ} (hj : j ≤ n) :
    aux_sym_6129 (nnreal_aux_3 D n (low γ j) E) (nnreal_aux_3 D n (low γ j') E) = (min j j' : ℕ) * integralPrimeNnrealDef p γ γ := by
  rw [(integral_finset_eq_of_zmod_lem (aux_lem_30232 hγ j) (aux_lem_30232 hγ j') 1 hE).2.2, D.aux_sym_3515 (le_trans (by norm_num) S.aux_sym_9678),
    ← Finset.sum_subset (Finset.range_mono ((min_le_left j j').trans hj)) fun i _ hi => by
      rcases min_le_iff.1 (not_lt.1 (Finset.mem_range.not.1 hi)) with h | h <;> simp [low, h.not_gt],
    Finset.sum_congr rfl (g := fun _ => integralPrimeNnrealDef p γ γ) fun i hi => by
      obtain ⟨h, h'⟩ := lt_min_iff.1 (Finset.mem_range.1 hi)
      simp [low, h, h', integralPrimeNnrealDef]]
  simp

theorem nnreal_exists_lem_2 (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 E) (a : Fin n → ℝ≥0) :
    ∃ δ : ℕ → ℝ → ℝ≥0, (∀ i, aux_sym_5666 p (δ i)) ∧ aux_sym_7087 (aux_sym_6141 W n E) (S.aux_sym_215 γ n a E) (nnreal_aux_3 D n δ E) := by
  obtain ⟨E', -, ind⟩ := aux_lem_9289 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.aux_lem_17258 ind.symm
  obtain ⟨aux_sym_2786, -, -, aux_sym_10934, -⟩ := nnreal_of_zmod_lem_9 (D := D) hE hB
  have G : AuxNs6542 (aux_sym_6141 W n E) (finsetDef_338 W n B E) (AuxNs4970.zmodDef_190 D E)
      fun x y => ∃ j ≤ n, x = S.G γ n j E ∧ y = nnreal_aux_3 D n (low γ j) E := by
    refine ⟨aux_sym_2786, AuxNs4970.aux_lem_26008 hE, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact aux_sym_10934 δ hδ
    · rintro _ _ ⟨j, -, -, rfl⟩
      exact ⟨_, aux_lem_30232 hγ j, rfl⟩
    · rintro _ _ ⟨j, hj, rfl, rfl⟩
      exact S.aux_sym_8155 hγ hj hE
    · rintro _ _ _ _ ⟨j, hj, rfl, rfl⟩ ⟨j', hj', rfl, rfl⟩
      rw [S.aux_lem_11699 hγ hE hj, S.gram γ γ n j j' E hγ hγ hj hj' hE]
  have span : Span _ (S.aux_sym_215 γ n a E) _ :=
    Span.aux_sym_4518 fun (j : Fin n) _ => .smul (a j) (.gen (S := fun x y =>
      ∃ j ≤ n, x = S.G γ n j E ∧ y = nnreal_aux_3 D n (low γ j) E) ⟨j + 1, j.2, rfl, rfl⟩)
  obtain ⟨δ, hδ, e⟩ := G.aux_lem_4523 span
  exact ⟨δ, hδ, e ▸ G.aux_lem_29589 span⟩

end aux_sym_10109
end aux_sym_4249.AuxNs4096
