import Proofs.IntermediateField.IntermediateFieldAlgHomFilter2

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

theorem sum_iff_lem_10 {k K J : Type} [Field k] [Field K] [Algebra k K] [Fintype J] {v : AbsoluteValue k ℝ}
    (aux_sym_6589 : IsNonarchimedean v) {A : Set K} {g : J → K} (h : ∀ a ∈ A, ∃ t, g t = a) (h' : ∀ t, g t ∈ A ∨ g t = 0)
    (φ : K) : φ ∈ aux_sym_113 v A ↔ ∃ c : J → k, (∀ t, v (c t) ≤ 1) ∧ φ = ∑ t, c t • g t := by
  constructor
  · rintro ⟨n, c, q, h1, rfl⟩
    refine Finset.sum_induction _ (fun φ => ∃ c : J → k, (∀ t, v (c t) ≤ 1) ∧ φ = ∑ t, c t • g t) ?_
      ⟨0, by simp, by simp⟩ fun i _ => ?_
    · rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
      exact ⟨c + c', fun t => (aux_sym_6589 _ _).trans (max_le (hc t) (hc' t)), by simp [add_smul, Finset.sum_add_distrib]⟩
    · obtain ⟨t, ht⟩ := h _ (h1 i).1
      refine ⟨fun t' => if t' = t then c i else 0, fun t' => ?_, by simp [ite_smul, ht]⟩
      beta_reduce
      split_ifs
      exacts [(h1 i).2, by simp]
  · rintro ⟨c, hc, rfl⟩
    let e := (Fintype.equivFin {t // g t ∈ A}).symm
    refine ⟨_, fun i => c (e i), fun i => g (e i), fun i => ⟨(e i).2, hc _⟩, ?_⟩
    rw [e.sum_comp fun t => c t • g t, ← Finset.sum_subtype (Finset.univ.filter fun t => g t ∈ A) (by simp)
      fun t => c t • g t]
    exact (Finset.sum_filter_of_ne fun t _ h => (h' t).resolve_right fun e => h (by rw [e, smul_zero])).symm

theorem aux_lem_7766 : AuxNs1395 := by
  intro cl aux_sym_7413 re _ S k K _ _ _ _ D hD v aux_sym_6589 ν
  obtain ⟨m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, aux_sym_8362⟩ := aux_lem_21222 S.n₀ S.n₁
  obtain ⟨q0, hE, bas⟩ := hD.cell ν
  have mem (w hw i) := AuxNs146.aux_sym_208 (bas w hw) i
  have re := re k K D.X S.s D.b hD.branch
  have hg (j) : D.Q j ∈ aux_sym_7090 D.X D.b S.L := hD.aux_sym_7090.1.le ⟨j, rfl⟩
  have aux_sym_10975 {w : ℕ} {φ} (h : φ ∈ D.X.R w 0) (j) : AuxNs346 (D.Q j) φ ((D.Q j).val φ) :=
    ⟨((re w φ h).2.2.2 _ (hg j).1 (hg j).2.1).1, rfl⟩
  have aux_sym_8054 {w : ℕ} {φ} (h : φ ∈ D.X.R w 0) (j) : AuxNs346 (D.Q j) (D.X.D φ) ((D.Q j).val (D.X.D φ)) :=
    ⟨((re w φ h).2.2.2 _ (hg j).1 (hg j).2.1).2, rfl⟩
  have mul {w w' : ℕ} {φ ψ} (h : φ ∈ D.X.R w 0) (h' : ψ ∈ D.X.R w' 0) (e : w + w' = 2 * S.n₀ + S.n₁ + 1) :
    φ * ψ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0 := e ▸ (re w φ h).1 w' ψ h'
  have e2 : 2 + (2 * S.n₀ + S.n₁ - 1) = 2 * S.n₀ + S.n₁ + 1 := by have := hD.low.2.1; omega
  let g : AuxNs6542 S → K := Sum.elim (fun t => (D.G ν _ t.1 * D.X.D (D.G ν _ t.2.1) - D.G ν _ t.2.1 * D.X.D (D.G ν _ t.1)) *
    D.G ν _ t.2.2) (Sum.elim (fun t => if ν ≤ t.1.1 then D.G ν _ t.1 * D.G ν _ t.2 else 0) fun t => D.q ν • D.G ν _ t)
  have g1 (t) : g t ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0 ∧ ∀ j, AuxNs346 (D.Q (S.σ j)) (g t) ((D.aux_decl_164 ν).aux_sym_1281 ν j t) := by
    rcases t with t | t | t
    · exact ⟨mul ((re _ _ (mem _ aux_sym_1112 _)).2.1 _ (mem _ aux_sym_1112 _)) (mem _ aux_sym_9946 _) (by omega), fun j =>
        (((aux_sym_10975 (mem _ aux_sym_1112 _) _).mul cl (aux_sym_8054 (mem _ aux_sym_1112 _) _)).aux_sym_60 cl
          ((aux_sym_10975 (mem _ aux_sym_1112 _) _).mul cl (aux_sym_8054 (mem _ aux_sym_1112 _) _))).mul cl (aux_sym_10975 (mem _ aux_sym_9946 _) _)⟩
    · simp only [g, AuxNs204.aux_sym_1281, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
      split_ifs
      · exact ⟨mul (mem _ m1 _) (mem _ aux_sym_3185 _) e2, fun j => (aux_sym_10975 (mem _ m1 _) _).mul cl (aux_sym_10975 (mem _ aux_sym_3185 _) _)⟩
      · exact ⟨zero_mem _, fun j => by simpa using AuxNs346.const cl (y := D.Q (S.σ j)) 0⟩
    · exact ⟨Submodule.smul_mem _ _ (mem _ aux_sym_8362 _), fun j => (aux_sym_10975 (mem _ aux_sym_8362 _) _).smul cl _⟩
  have inj {φ ψ} (h : φ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0) (h' : ψ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0)
      (e : ∀ j, (D.Q (S.σ j)).val φ = (D.Q (S.σ j)).val ψ) : φ = ψ := by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp ((bas _ aux_sym_8362).2.ge (sub_mem h h'))
    have : a = 0 := Matrix.eq_zero_of_vecMul_eq_zero hE (funext fun j => by
      have h1 := (AuxNs346.aux_sym_39 cl Finset.univ fun i _ => (aux_sym_10975 (mem _ aux_sym_8362 i) (S.σ j)).smul cl (a i)).2
      rw [ha, ((aux_sym_10975 h _).aux_sym_60 cl (aux_sym_10975 h' _)).2, e, sub_self] at h1
      exact h1.symm)
    rw [← sub_eq_zero, ← ha, this]
    simp
  have pos : 0 < detISupProdDef v ((D.aux_decl_164 ν).aux_sym_1281 ν) 1 := by
    refine lt_of_lt_of_le ?_ (((aux_sym_7413.aux_sym_6674 k _ _ ((D.aux_decl_164 ν).aux_sym_1281 ν)).2 v 1 fun _ => zero_le_one).2.1
      fun t => .inr (.inr t))
    have : ((D.aux_decl_164 ν).aux_sym_1281 ν).submatrix id (fun t => .inr (.inr t)) =
      D.q ν • ((D.aux_decl_164 ν).E.submatrix id S.σ).transpose := rfl
    rw [this, Matrix.det_smul, Matrix.det_transpose]
    simpa using v.pos (mul_ne_zero (pow_ne_zero _ q0) hE)
  have one (t : AuxNs6542 S) : ∃ c, (1 : AuxNs6542 S → ℝ) t = v c := ⟨1, by simp⟩
  have c1 (t) : ∃ c, (D.aux_decl_164 ν).auxDef_9817 v ν t = v c := by
    obtain ⟨c, hc⟩ := (aux_sym_7413.fld_2268 k _ _ v ((D.aux_decl_164 ν).aux_sym_1281 ν) 1 aux_sym_6589 one).1
    rcases t with t | t
    exacts [⟨1, by simp [AuxNs204.auxDef_9817]⟩, ⟨c⁻¹, by simp [AuxNs204.auxDef_9817, hc]⟩]
  refine ⟨c1, ?_, fun η => ?_⟩
  · refine lt_of_lt_of_le ?_ (((aux_sym_7413.aux_sym_6674 k _ _ ((D.aux_decl_164 ν).auxDef_10440 ν)).2 v _ fun t =>
      (c1 t).elim fun c h => h ▸ v.nonneg c).2.1 Sum.inl)
    have : ((D.aux_decl_164 ν).auxDef_10440 ν).submatrix id Sum.inl = 1 := by
      ext i j
      simp [AuxNs204.auxDef_10440, Matrix.one_apply]
    simp [this, AuxNs204.auxDef_9817]
  have key (a : Fin (dim S.g 2) → k) (j) : (∃ c : AuxNs6542 S → k, (∀ t, v (c t) ≤ 1) ∧
      (∑ i, a i • D.G ν 2 i) * D.G ν _ j = ∑ t, c t • g t) ↔ ∀ σ i,
        v (∑ l, a l * (D.aux_decl_164 ν).auxDef_10440 ν l (.inr (j, σ, i))) * (D.aux_decl_164 ν).auxDef_9817 v ν (.inr (j, σ, i)) ≤ 1 := by
    have h1 (l) := ((AuxNs346.aux_sym_39 cl Finset.univ fun i _ => (aux_sym_10975 (mem _ m1 i) (S.σ l)).smul cl (a i)).mul cl
      (aux_sym_10975 (mem _ aux_sym_3185 j) _)).2
    have h2 (c : AuxNs6542 S → k) (l) := (AuxNs346.aux_sym_39 cl Finset.univ fun t _ => ((g1 t).2 l).smul cl (c t)).2
    have h3 (c : AuxNs6542 S → k) : (∀ l, (D.Q (S.σ l)).val ((∑ i, a i • D.G ν 2 i) * D.G ν _ j) =
        (D.Q (S.σ l)).val (∑ t, c t • g t)) ↔ (∑ i, a i • fun l => (D.aux_decl_164 ν).A i (S.σ l) * (D.aux_decl_164 ν).D j (S.σ l)) =
          ((D.aux_decl_164 ν).aux_sym_1281 ν).mulVec c := by
      rw [funext_iff]
      refine forall_congr' fun l => ?_
      rw [h1, h2, Finset.sum_mul, Finset.sum_apply]
      exact Eq.congr (Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
    refine Iff.trans (exists_congr fun c => and_congr_right fun _ => Iff.trans ⟨fun h l => by rw [h], inj
      (mul (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem _ m1 i)) (mem _ aux_sym_3185 j) e2)
      (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (g1 t).1)⟩ (h3 c))
      ((aux_sym_7413.span k _ _ v _ 1 aux_sym_6589 one pos _).trans (forall₂_congr fun σ i => ?_))
    rw [← Matrix.cramer_apply, map_sum, Finset.sum_apply, AuxNs204.auxDef_9817, Sum.elim_inr, mul_inv_le_iff₀ pos, one_mul]
    simp only [Matrix.cramer_apply, Matrix.det_updateCol_smul]
    rfl
  have aux_sym_10648 (a : Fin (dim S.g 2) → k) : aux_sym_2804 v ((D.aux_decl_164 ν).auxDef_10440 ν) ((D.aux_decl_164 ν).auxDef_9817 v ν) a ≤ 1 ↔ (∀ i, v (a i) ≤ 1) ∧
      ∀ j σ i, v (∑ l, a l * (D.aux_decl_164 ν).auxDef_10440 ν l (.inr (j, σ, i))) * (D.aux_decl_164 ν).auxDef_9817 v ν (.inr (j, σ, i)) ≤ 1 := by
    refine Iff.trans ⟨fun h t => (le_ciSup (Finite.bddAbove_range _) t).trans h, fun h => Real.iSup_le h zero_le_one⟩
      (Sum.forall.trans (and_congr ?_ ?_))
    · simp [AuxNs204.auxDef_10440, AuxNs204.auxDef_9817]
    · simp only [Prod.forall]
  have aux_sym_3044 (φ) := sum_iff_lem_10 aux_sym_6589 (g := g) (A := {φ | ∃ i i' l, φ = (D.G ν S.n₀ i * D.X.D (D.G ν S.n₀ i') -
      D.G ν S.n₀ i' * D.X.D (D.G ν S.n₀ i)) * D.G ν S.n₁ l} ∪ {φ | ∃ (i : Fin (dim S.g 2)) (l : _), (ν : ℕ) ≤ i ∧
        φ = D.G ν 2 i * D.G ν (2 * S.n₀ + S.n₁ - 1) l} ∪ .range fun i => D.q ν • D.G ν (2 * S.n₀ + S.n₁ + 1) i)
    (by
      rintro _ ((⟨i, i', l, rfl⟩ | ⟨i, l, h, rfl⟩) | ⟨i, rfl⟩)
      exacts [⟨.inl (i, i', l), rfl⟩, ⟨.inr (.inl (i, l)), if_pos h⟩, ⟨.inr (.inr i), rfl⟩])
    (by
      rintro (t | t | t)
      · exact .inl (.inl (.inl ⟨_, _, _, rfl⟩))
      · by_cases h : ν ≤ t.1.1
        exacts [.inl (.inl (.inr ⟨_, _, h, if_pos h⟩)), .inr (if_neg h)]
      · exact .inl (.inr ⟨t, rfl⟩)) φ
  have aux_sym_2063 := sum_iff_lem_10 aux_sym_6589 (g := D.G ν 2) (fun _ h => h) fun t => .inl ⟨t, rfl⟩
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha, rfl⟩ := (aux_sym_2063 η).mp h1
    exact ⟨a, (aux_sym_10648 a).mpr ⟨ha, fun j => (key a j).mp ((aux_sym_3044 _).mp (h2 j))⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(aux_sym_2063 _).mpr ⟨a, ((aux_sym_10648 a).mp ha).1, rfl⟩, fun j => (aux_sym_3044 _).mpr ((key a j).mpr (((aux_sym_10648 a).mp ha).2 j))⟩

end aux_sym_5167.AuxNs6225.AuxStruct29
