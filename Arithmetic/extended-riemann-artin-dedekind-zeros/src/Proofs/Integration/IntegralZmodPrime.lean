module
public import Proofs.Measure.MeasureIntegralZmod12
public import Proofs.Finset.NnrealFinsetCardEq5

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
  aux_eq_zero_lem_1626 fun _ _ => aux_sym_10020.zero_smul' _

theorem aux_eq_lem_5270 (γ : ℝ → ℝ≥0) (t : ℝ≥0) (a : Fin n → ℝ≥0) (E : aux_sym_1797 → ZMod (p ^ n)) :
    S.aux_sym_215 γ n (t • a) E = t • S.aux_sym_215 γ n a E := by
  rw [aux_sym_215, aux_sym_215, aux_sym_670]
  exact aux_eq_lem_11186 fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

theorem aux_lem_6546 (hγ : aux_sym_8188 p γ) {j : ℕ} (hj : j ≤ n) (E : aux_sym_1797 → ZMod (p ^ n)) :
    Cone (S.aux_sym_1281 n E) (S.G γ n j E) :=
  .gen (.inl ⟨γ, j, hγ, hj, rfl⟩)

theorem aux_lem_6181 (hγ : aux_sym_8188 p γ) (t : ℝ≥0) (j : Fin n) (E : aux_sym_1797 → ZMod (p ^ n)) :
    Cone (S.aux_sym_1281 n E) (t • S.G γ n (j + 1) E) :=
  .smul t (S.aux_lem_6546 hγ j.2 E)

theorem aux_lem_533 (E : aux_sym_1797 → ZMod (p ^ n)) : Cone (S.aux_sym_1281 n E) (aux_sym_9505 W E) :=
  .gen (.inr (.inr rfl))

variable [W.IsDense]

theorem aux_sym_1865 (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 E) (a : Fin n → ℝ≥0) :
    Cone (S.aux_sym_1281 n E) (S.aux_sym_215 γ n a E) :=
  (S.aux_lem_5543 hE).1.aux_mem_lem_868 fun j _ => S.aux_lem_6181 hγ (a j) j E

theorem eq_of_nnreal_lem_528 (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 E) (a b : Fin n → ℝ≥0) :
    S.aux_sym_215 γ n (a + b) E = S.aux_sym_215 γ n a E ⊞₂ S.aux_sym_215 γ n b E := by
  have flat := (S.aux_lem_5543 (n := n) hE).1
  have m := fun c j => S.aux_lem_6181 hγ c j E
  rw [aux_sym_215, aux_sym_215, aux_sym_215, ← flat.aux_sym_8544 (fun j _ => m (a j) j) fun j _ => m (b j) j]
  refine aux_eq_lem_11186 fun j _ => flat.ext (m _ j) (flat.box _ (m _ j) _ (m _ j)) fun z hz => ?_
  rw [flat.add _ (m _ j) _ (m _ j) z hz, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, Pi.add_apply,
    NNReal.coe_add, add_mul]

theorem eq_of_nnreal_lem_56 (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 E) {a : Fin n → ℝ≥0} (j : Fin n)
    (ha : ∀ j' ≠ j, a j' = 0) : S.aux_sym_215 γ n a E = a j • S.G γ n (j + 1) E :=
  (S.aux_lem_5543 hE).1.aux_eq_lem_3505 (Finset.mem_univ j) (S.aux_lem_6181 hγ _ j E) fun j' _ e => by
    rw [ha j' e, aux_sym_10020.zero_smul']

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
  rw [aux_sym_876, aux_sym_215, (S.aux_lem_5543 hE).1.sum_lem_175 (S.aux_lem_533 E) fun j _ => S.aux_lem_6181 hγ (a j) j E,
    AuxNs1028.aux_sym_127]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eq_of_nnreal_lem_359, S.aux_sym_3703 hγ j.2 hE]
  push_cast
  ring

theorem of_nnreal_lem_257 (hγ : aux_sym_8188 p γ) (a : Fin n → ℝ≥0) : AuxStruct273 (S.aux_sym_215 γ n a) where
  eqv g E hE := by
    rw [aux_sym_215, aux_sym_215, eq_of_finset_lem_52]
    exact aux_eq_lem_11186 fun j _ => ((S.aux_sym_10068 hγ j.2).eqv.smul (a j)) g E hE
  aux_sym_3123 E hE := ((S.aux_lem_5543 hE).2 _ (S.aux_sym_1865 hγ hE a)).1

theorem eq_of_zmod_nnreal_lem_14 (hγ : aux_sym_8188 p γ) (a : Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : AuxNs2909 E) :
    S.aux_sym_215 γ n a (fun ω => β * E ω) = S.aux_sym_215 γ n a E := by
  simp only [aux_sym_215]
  exact aux_eq_lem_11186 fun j _ => by rw [S.aux_sym_2542 hγ j.2 β hE]

private theorem aux_eq_lem_11881 {E E' : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.aux_sym_1281 n E) x) (hx' : Cone (S.aux_sym_1281 n E) x') (hy : Cone (S.aux_sym_1281 n E') y)
    (hy' : Cone (S.aux_sym_1281 n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := aux_sym_3104.1 hE
  have c := (S.aux_lem_5543 h₁).2
  have c' := (S.aux_lem_5543 h₂).2
  exact (dist_eq_lem_155 ind (c x hx).1 (c x' hx').1 (c _ (hx.box hx')).1 (c x hx).2 (c x' hx').2
    (c' y hy).2 (c' y' hy').2).2.2.symm

private theorem aux_sym_9039 (hγ : aux_sym_8188 p γ) {χ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : AuxNs4970.AuxStruct242 χ (S.aux_sym_215 γ n a) (S.aux_sym_215 γ n b))
    (s' : AuxNs4970.AuxStruct242 χ (S.aux_sym_215 γ n a') (S.aux_sym_215 γ n b')) :
    AuxNs4970.AuxStruct242 χ (S.aux_sym_215 γ n (a + a')) (S.aux_sym_215 γ n (b + b')) := fun E E' hE => by
  obtain ⟨h₁, h₂, -⟩ := aux_sym_3104.1 hE
  have hs := AuxNs4970.of_zmod_lem_22 hE χ
  have h₃ := (aux_sym_3104.1 hs).1
  have m := fun {E : aux_sym_1797 → ZMod (p ^ n)} (h : AuxNs2909 E) => S.aux_sym_1865 hγ h
  rw [S.eq_of_nnreal_lem_528 hγ h₃ a a', S.eq_of_nnreal_lem_528 hγ h₂ b b', S.eq_of_nnreal_lem_528 hγ h₁ a a',
    S.aux_eq_lem_11881 hs (m h₃ a) (m h₃ a') (m h₂ b) (m h₂ b'),
    S.aux_eq_lem_11881 hE (m h₁ a) (m h₁ a') (m h₂ b) (m h₂ b'),
    s E E' hE, s' E E' hE]

theorem of_zmod_nnreal_lem_51 (hγ : aux_sym_8188 p γ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0}
    (hab : ∀ m, AuxNs1028.aux_sym_5807 a m ≤ AuxNs1028.aux_sym_5807 b m) :
    AuxNs4970.AuxStruct242 χ (S.aux_sym_215 γ n a) (S.aux_sym_215 γ n b) := by
  classical
  let P := fun (A B : Unit × Fin n → ℝ≥0) =>
    AuxNs4970.AuxStruct242 χ (S.aux_sym_215 γ n fun j => A ((), j)) (S.aux_sym_215 γ n fun j => B ((), j))
  have one : ∀ (j : Fin n) (t : ℝ≥0) E, AuxNs2909 E →
      S.aux_sym_215 γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E =
        t • S.G γ n (j + 1) E :=
    fun j t E hE => by
      rw [S.eq_of_nnreal_lem_56 hγ hE j fun k hk =>
          Pi.single_eq_of_ne (fun e => hk (congrArg Prod.snd e)) _,
        Pi.single_eq_same]
  exact AuxNs4970.of_nnreal_lem_295 (P := P) 0 (A := fun q => a q.2) (B := fun q => b q.2)
    (fun _ _ _ _ s s' => S.aux_sym_9039 hγ s s')
    (fun B E E' _ => by
      change S.aux_sym_215 γ n 0 _ ⊞₂ _ = S.aux_sym_215 γ n 0 _ ⊞₂ _
      rw [S.aux_lem_1866, S.aux_lem_1866])
    (fun _ _ _ h => absurd h (Nat.not_lt_zero _))
    (fun _ j j' t h => by
      simpa using (((S.sh γ n (j + 1) (j' + 1) 0 hγ j.2 j'.2 (by simp; omega)).mul χ).smul t).congr
        (one j t) (one j' t))
    fun _ m => hab m

theorem sum_of_nnreal_lem_4 (hγ : aux_sym_8188 p γ) (le : ∀ μ, γ μ ≤ lam) (a : Fin n → ℝ≥0) :
    Le (S.aux_sym_215 γ n a) fun E => (lam * ∑ j, a j) • aux_sym_9505 W E := by
  classical
  rcases n with _ | n
  · intro E E' _
    rw [Subsingleton.elim a 0, S.aux_lem_1866, S.aux_lem_1866]
  set c := ∑ j, a j
  let b : Fin (n + 1) → ℝ≥0 := Pi.single (Fin.last n) c
  have hab : ∀ m, AuxNs1028.aux_sym_5807 a m ≤ AuxNs1028.aux_sym_5807 b m := fun m => by
    unfold AuxNs1028.aux_sym_5807
    rcases le_or_gt m n with hm | hm
    · rw [Finset.sum_eq_single (f := fun j : Fin (n + 1) => if m ≤ (j : ℕ) then b j else 0)
        (Fin.last n)
        (fun j _ hj => by simp [b, Pi.single_eq_of_ne hj]) (by simp)]
      simpa [b, hm] using Finset.sum_le_sum fun j _ => (by split_ifs <;> simp : _ ≤ a j)
    · exact (Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 fun h => absurd h (by omega)).trans_le
        zero_le
  have le₁ : Le (S.aux_sym_215 γ (n + 1) a) fun E => c • S.G γ (n + 1) (n + 1) E :=
    AuxNs4970.aux_iff_lem_1824.1 ((S.of_zmod_nnreal_lem_51 hγ 1 hab).congr (fun _ _ => rfl) fun E hE => by
      rw [S.eq_of_nnreal_lem_56 hγ hE (Fin.last n) fun j hj => Pi.single_eq_of_ne hj _]
      simp [b])
  have aux_sym_2841 : AuxStruct273 fun E => c • S.G γ (n + 1) (n + 1) E :=
    ⟨(S.aux_sym_10068 hγ le_rfl).eqv.smul c,
      fun E hE => ((S.aux_lem_5543 hE).2 _ (.smul c (S.aux_lem_6546 hγ le_rfl E))).1⟩
  have hz : (fun E : aux_sym_1797 → ZMod (p ^ (n + 1)) => (lam * c) • aux_sym_9505 W E) = fun E => c • lam • aux_sym_9505 W E :=
    funext fun E => by rw [mul_comm, mul_smul]
  rw [hz]
  exact aux_sym_1256.Le.trans (S.of_nnreal_lem_257 hγ a).eqv aux_sym_2841 ((aux_lem_13833.smul lam).smul c) le₁
    (AuxNs4970.aux_iff_lem_1824.1 ((AuxNs4970.aux_iff_lem_1824.2 (S.aux_sym_9613 hγ le le_rfl)).smul c))

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem aux_lem_30232 (hγ : aux_sym_8188 p γ) (j i : ℕ) : aux_sym_5666 p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, aux_sym_8188.aux_sym_256.1]

theorem nnreal_exists_lem_2 (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 E) (a : Fin n → ℝ≥0) :
    ∃ δ : ℕ → ℝ → ℝ≥0, (∀ i, aux_sym_5666 p (δ i)) ∧
      aux_sym_7087 (aux_sym_6141 W n E) (S.aux_sym_215 γ n a E) (nnreal_aux_3 D n δ E) := by
  let R := fun x y : W.M.F => ∃ j ≤ n, x = S.G γ n j E ∧ y = nnreal_aux_3 D n (low γ j) E
  obtain ⟨E', -, ind⟩ := aux_lem_9289 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.aux_lem_17258 ind.symm
  obtain ⟨aux_sym_2786, -, -, aux_sym_10934, -⟩ := nnreal_of_zmod_lem_9 (D := D) hE hB
  have G : AuxNs6542 (aux_sym_6141 W n E) (finsetDef_338 W n B E) (AuxNs4970.zmodDef_190 D E) R := by
    refine ⟨aux_sym_2786, AuxNs4970.aux_lem_26008 hE, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact aux_sym_10934 δ hδ
    · rintro x y ⟨j, -, -, rfl⟩
      exact ⟨_, aux_lem_30232 hγ j, rfl⟩
    · rintro x y ⟨j, hj, rfl, rfl⟩
      exact S.aux_sym_8155 hγ hj hE
    · rintro x y x' y' ⟨j, hj, rfl, rfl⟩ ⟨j', hj', rfl, rfl⟩
      have term : ∀ i, ∫ μ, (low γ j i μ * low γ j' i μ : ℝ) ∂measureEnnrealDef p =
          if i < min j j' then integralPrimeNnrealDef p γ γ else 0 := fun i => by
        by_cases h : i < j <;> by_cases h' : i < j' <;> simp [low, h, h', integralPrimeNnrealDef, lt_min_iff]
      rw [(integral_finset_eq_of_zmod_lem (aux_lem_30232 hγ j) (aux_lem_30232 hγ j') 1 hE).2.2,
        D.aux_sym_3515 (by have := S.aux_sym_9678; omega),
        Finset.sum_congr rfl fun i _ => term i,
        ← Finset.sum_subset (Finset.range_mono ((min_le_left j j').trans hj)) fun i _ hi =>
          ite_eq_right (Finset.mem_range.not.1 hi),
        Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.1 hi), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, S.gram γ γ n j j' E hγ hγ hj hj' hE]
  have span : Span R (S.aux_sym_215 γ n a E)
      (aux_sym_4518 Finset.univ fun j : Fin n => a j • nnreal_aux_3 D n (low γ (j + 1)) E) :=
    Span.aux_sym_4518 fun j _ => .smul _ (.gen ⟨j + 1, j.2, rfl, rfl⟩)
  obtain ⟨δ, hδ, e⟩ := G.aux_lem_4523 span
  exact ⟨δ, hδ, e ▸ G.aux_lem_29589 span⟩

end aux_sym_10109
end aux_sym_4249.AuxNs4096
