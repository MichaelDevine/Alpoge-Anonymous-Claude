import Proofs.MvPolynomial.MvpolyPrimeNnrealEq2
import Proofs.MvPolynomial.MvpolyNnrealFinsetEq4
import Proofs.ZMod.ZmodPrimeLog5
import Proofs.Finset.FinsetSumLe28
import Proofs.MvPolynomial.MvpolyPolyAlgHomLe7

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs6241
open aux_sym_5167 aux_sym_5167.aux_sym_10514 aux_sym_319
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial AuxNs6095
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

theorem sum_le_of_list_lem_2 {α : Type} (L : List α) (w c : α → ℝ) (D : ℝ)
    (h : ∀ f ∈ L, 0 ≤ w f ∧ c f ≤ D) :
    (L.map fun f => w f * c f).sum ≤ (L.map w).sum * D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h a (by simp)).2 (h a (by simp)).1)
      (ih fun f hf => h f (List.mem_cons_of_mem a hf))

theorem finset_sum_le_lem_25 {r : ℕ → ℝ} {A B : ℝ} {s : ℕ} (hr : ∀ j, 0 ≤ r j) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (step : ∀ i < s, r i ≤ A * ∑ j ∈ Finset.range i, r j + B) :
    ∀ j ≤ s, ∑ j' ∈ Finset.range j, r j' + B ≤ (A + 2) ^ j * B := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h' := step j (by omega)
    have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr j
    have h4 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : (0 : ℝ) ≤ A + 2)
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [mul_nonneg hA hB]

section AuxNs1889
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}

theorem eq_zero_of_finset_lem_29 {y y' : ι → ℤ} {T : Finset ι} {x : ℝ} {F : AuxStruct4 (aux_sym_7932 p) dep} (hx : 0 ≤ x)
    (aux_sym_6874 : ∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l])
    (hF : F ∈ submoduleComapDef dep (aux_sym_7932 p) (wittDef_21 p (aux_sym_7932 p) y) (aux_sym_5845 T) x) :
    ev (aux_sym_7932 p) dep (wittDef_21 p (aux_sym_7932 p) y') F = 0 := by
  have h := aux_iff_lem_394.1 (aux_lem_9297 p dep y y' T T x aux_sym_6874 subset_rfl hF) 0
      (by simpa [aux_sym_377] using hx)
  rwa [aux_lem_13119, Module.End.one_apply] at h

theorem le_of_finset_lem_123 {N e : ℝ} {k : ℕ} {y : V → ι → ℤ} {len : aux_sym_7815 (AuxNs4792 ι V) → aux_sym_7815 (AuxNs4792 ι V) → ℝ}
    (aux_sym_8186 : aux_decl_949 p dep N e k y len) (hN : 0 ≤ N) {z w : V} {T T' : Finset ι} {a c : ℝ}
    (hT : T.Nonempty)
    (sub : T ⊆ T') (hc : a + 2 * e ≤ c) (aux_sym_6874 : ∀ l ∈ T, y w l ≡ y z l [ZMOD (p : ℤ) ^ dep l]) :
    len (.atom (.t z T' a)) (.atom (.t w T c)) ≤ 1 / k :=
  aux_sym_8186.upper z w [] T T' a c hT sub fun _ _ h =>
    eq_zero_of_finset_lem_29 (mul_nonneg (by linarith) hN) aux_sym_6874 (h w List.mem_cons_self)
end AuxNs1889

def auxDef_13487 {ι : Type} {s B : ℕ} (e : ℝ) : AuxNs395 ι s B → ℝ
  | .inr (.inl i) => (3 + 2 * ((s : ℝ) - (i : ℕ))) * e
  | _ => 0

theorem aux_le_lem_285 {ι : Type} {s B : ℕ} {e : ℝ} (he : 0 ≤ e) (i : Fin s) :
    3 * e ≤ auxDef_13487 e (.inr (.inl i) : AuxNs395 ι s B) ∧
        auxDef_13487 e (.inr (.inl i) : AuxNs395 ι s B) ≤
        (3 + 2 * s) * e := by
  have h₁ : ((i : ℕ) : ℝ) ≤ s := Nat.cast_le.2 i.2.le
  have h₂ : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) he, mul_le_mul_of_nonneg_right (by linarith) he⟩

variable [AuxNs32] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ}
  [Fact p.Prime]
  {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {N e : ℝ}
  {y' : AuxNs395 ι s (aux_sym_319.auxDef_4559 ι n s k) → AuxNs6835 ι κ φ s → ℤ}
  {len : aux_sym_7815 (AuxNs4792 (AuxNs6835 ι κ φ s) (AuxNs395 ι s (aux_sym_319.auxDef_4559 ι n s k))) →
      aux_sym_7815 (AuxNs4792 (AuxNs6835 ι κ φ s) (AuxNs395 ι s (aux_sym_319.auxDef_4559 ι n s k))) → ℝ}

theorem le_of_mvpoly_eval_lem (span : AuxNs4345) (hL : aux_decl_998 ι κ φ n s k) (hk : 1 ≤ k) (hn : 0 < n)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp : AuxNs32.sz k < p) (hN : 0 < N) (hy : auxDef_11475 p n y'
        (aux_sym_2469 (s := s) (k := k) n z ρ u)) (he : 0 ≤ e)
    (aux_sym_8186 : aux_decl_949 p (aux_sym_7386 ι κ φ n s) N e (AuxNs32.sz k) y' len) (i : Fin s) {a : ℝ}
    (ha : a + 5 * e ≤ auxDef_348 k s) :
    len (.atom (.t (.inr (.inl i)) (aux_sym_7844 κ i) a)) (finsetDef_76 κ n i) ≤
        1 / (AuxNs32.sz k : ℕ) := by
  have hθ := hL.pos
  have h_step_37396 := MvpolyNnrealNs.aux_le_lem_738 (s := s) hk
  have dep : ∀ l, aux_sym_7386 ι κ φ n s l ≤ n := fun l => by unfold aux_sym_7386; split <;> omega
  obtain ⟨ws, hws, mem⟩ : ∃ ws, (finsetDef_76 κ n i :
      aux_sym_7815 (AuxNs4792 (AuxNs6835 ι κ φ s) (AuxNs395 ι s (aux_sym_319.auxDef_4559 ι n s k)))) =
      auxDef_3354 (.inr (.inr (i, fun _ => 0))) ws (aux_sym_7844 κ i) (2 * auxDef_348 k s) ∧ ∀ g,
          .inr (.inr (i, auxDef_13973 g)) ∈ ws := by
    classical
    refine ⟨(Finset.univ : Finset (ι → Fin (auxDef_4559 ι n s k + 1))).toList.map fun g =>
        .inr (.inr (i, auxDef_13973 g)), ?_,
      fun g => List.mem_map.2 ⟨g, by simp, rfl⟩⟩
    unfold finsetDef_76 auxDef_3354
    rw [List.map_map]
    rfl
  rw [hws]
  refine aux_sym_8186.upper _ _ ws _ _ a _ ⟨_, MvpolyNnrealNs.aux_mem_lem_194 i⟩ subset_rfl fun q hq hind => ?_
  have hx : (1 + 3 * e) * auxDef_348 k s ≤ 2 * auxDef_348 k s - a - 2 * e := by nlinarith
  generalize 2 * auxDef_348 k s - a - 2 * e = x at hx hind
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hM : ((k : ℕ) : ℝ) * ((1 + 3 * e) * N) ≤ ((auxDef_4674 k s : ℕ) : ℝ) * (x * N) := by
    have h0 : (k : ℝ) / auxDef_348 k s ≤ auxDef_4674 k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    calc (k : ℝ) * ((1 + 3 * e) * N) ≤ auxDef_4674 k s * auxDef_348 k s * ((1 + 3 * e) * N) :=
          mul_le_mul_of_nonneg_right h0 (by positivity)
      _ = auxDef_4674 k s * ((1 + 3 * e) * auxDef_348 k s * N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx hN.le) (Nat.cast_nonneg _)
  have aux_sym_8921 : ∀ l, (aux_sym_2991 (Fintype.equivFin ι) ρ u i l).totalDegree ≤ k := by
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
    · simp only [aux_sym_2991, totalDegree_X]; exact hk
    · exact (totalDegree_rename_le _ _).trans (hρ c).1
    · exact (totalDegree_rename_le _ _).trans (hu j j.2 f)
    · simp only [aux_sym_2991]
      split_ifs
      · rw [totalDegree_X]; exact hk
      · simp
    · simp [aux_sym_2991]
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ, (∀ a, 0 ≤ ω a ∧ ω a ≤
      AuxNs32.aux_sym_7090 (Fintype.card ι) n (auxDef_4674 k s)) →
      q ∈ submoduleComapDef (aux_sym_7386 ι κ φ n s) (aux_sym_7932 p) (wittDef_21 p (aux_sym_7932 p) fun l =>
          eval ω (aux_sym_2991 (Fintype.equivFin ι) ρ u i l))
        (aux_sym_5845 (aux_sym_7844 κ i)) (0 + x * N) := by
    intro ω hω
    let g₀ : ι → Fin (auxDef_4559 ι n s k + 1) := fun m =>
      ⟨(ω (Fintype.equivFin ι m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    let g : ι → Fin (aux_sym_319.auxDef_4559 ι n s k + 1) := auxDef_13973 g₀
    have hg : ∀ m, (g m : ℤ) = ω (Fintype.equivFin ι m) := fun m => Int.toNat_of_nonneg (hω _).1
    have h_step_22505 : ω = fun a => (g ((Fintype.equivFin ι).symm a) : ℤ) := by
      funext a
      rw [hg, Equiv.apply_symm_apply]
    have aux_sym_398 : ∀ l, eval ω (aux_sym_2991 (Fintype.equivFin ι) ρ u i l) =
        aux_sym_2469 (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l := by
      intro l
      rw [eq_of_mvpoly_lem_12, h_step_22505]
      exact eval_eq_of_mvpoly_lem_37 (Fintype.equivFin ι) ρ u i (fun m => (g m : ℤ)) l
    rw [zero_add]
    refine aux_lem_9297 p (aux_sym_7386 ι κ φ n s) (y' (.inr (.inr (i, g)))) _ (aux_sym_7844 κ i)
        (aux_sym_7844 κ i) (x * N)
        (fun l _ => ?_) subset_rfl
      (hind _ (List.mem_cons_of_mem _ (mem g₀)))
    show y' (.inr (.inr (i, g))) l ≡ eval ω (aux_sym_2991 (Fintype.equivFin ι) ρ u i l)
        [ZMOD (p : ℤ) ^ aux_sym_7386 ι κ φ n s l]
    rw [aux_sym_398]
    exact (hy _ l).of_dvd (pow_dvd_pow _ (dep l))
  have key := span (Fintype.card ι) n (auxDef_4674 k s) p (lt_trans hL.aux_sym_7090 hp) (aux_sym_7932 p)
      (AuxNs6835 ι κ φ s)
      (aux_sym_7386 ι κ φ n s)
    (aux_sym_2991 (Fintype.equivFin ι) ρ u i) k (aux_sym_7844 κ i) ((1 + 3 * e) * N) (x * N) 0 q dep aux_sym_8921
        (mul_pos hx0 hN) hM
    (aux_sym_6919.2 fun a ha => (aux_iff_lem_1151.1 hq a ha).le) hgr (fun a => z ((Fintype.equivFin ι).symm a))
  refine eq_zero_of_finset_lem_29 le_rfl (fun l _ => ?_) key
  show eval (fun a => z ((Fintype.equivFin ι).symm a)) (aux_sym_2991 (Fintype.equivFin ι) ρ u i l) ≡
    y' (.inr (.inl i)) l [ZMOD (p : ℤ) ^ aux_sym_7386 ι κ φ n s l]
  rw [eval_eq_of_mvpoly_lem_37]
  exact ((of_mvpoly_eval_lem_7 (k := k) z ρ u i (fun c => (hρ c).2) l).trans (hy _ l).symm).of_dvd
      (pow_dvd_pow _ (dep l))

theorem lt_of_mvpoly_eval_lem (span : AuxNs4345) (hL : aux_decl_998 ι κ φ n s k) (hk : 1 ≤ k) (hn : 0 < n)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp : AuxNs32.sz k < p) (hN : 0 < N) (hy : auxDef_11475 p n y'
        (aux_sym_2469 (s := s) (k := k) n z ρ u)) (he : 0 ≤ e)
    (aux_sym_10411 : (2 * s + 8) * e ≤ auxDef_348 k s) (aux_sym_4685 :
        (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / auxDef_348 k s) ≤ AuxNs32.sz k)
    (aux_sym_8186 : aux_decl_949 p (aux_sym_7386 ι κ φ n s) N e (AuxNs32.sz k) y' len) {x : auxDef_1677 ι φ s k}
    {dp : AuxNs395 ι s (aux_sym_319.auxDef_4559 ι n s k) → AuxNs6835 ι κ φ s → ℝ} {dq : Fin s → φ → ℝ}
    (aux_sym_4142 : ∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f)
    (aux_sym_3898 : finsetSumDef_112 x dq)
    (hR : sumDef_221 (listDef_46 ι κ φ n s k x) (auxDef_13487 e) len dp (2 * e) (1 / (AuxNs32.sz k : ℕ)))
    (i : Fin s) :
    len (.atom (.t (.inr (.inl i)) (aux_sym_7844 κ i)
        (auxDef_13487 e (.inr (.inl i) : AuxNs395 ι s (aux_sym_319.auxDef_4559 ι n s k)))))
        (auxDef_14131 κ n x i) < 1 := by
  have hθ := hL.pos
  have aux_sym_5336 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_12408 : (0 : ℝ) < AuxNs32.sz k := by
    exact_mod_cast (show 0 < AuxNs32.sz k by have := AuxNs32.aux_sym_7269 k; omega)
  have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (AuxNs32.sz k : ℕ) := ⟨_, rfl⟩
  have aux_sym_5940 : 0 < η := hη ▸ one_div_pos.2 h_step_12408
  let S : Fin s → aux_sym_7815 (AuxNs4792 (AuxNs6835 ι κ φ s) (AuxNs395 ι s (aux_sym_319.auxDef_4559 ι n s k))) := fun i =>
    .atom (.t (.inr (.inl i)) (aux_sym_7844 κ i)
        (auxDef_13487 e (.inr (.inl i) : AuxNs395 ι s (aux_sym_319.auxDef_4559 ι n s k))))
  have top : ∀ i : Fin s, auxDef_13487 e (.inr (.inl i) :
      AuxNs395 ι s (aux_sym_319.auxDef_4559 ι n s k)) + 5 * e ≤
      auxDef_348 k s :=
      fun i => by
    linarith [(aux_le_lem_285 (ι := ι) (B := aux_sym_319.auxDef_4559 ι n s k) he i).2]
  let r : ℕ → ℝ := fun j => if h : j < s then len (S ⟨j, h⟩) (auxDef_14131 κ n x ⟨j, h⟩) + η else 0
  have hrj : ∀ i : Fin s, r i = len (S i) (auxDef_14131 κ n x i) + η := fun i => dif_pos i.2
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact add_nonneg (aux_sym_8186.nonneg _ _) aux_sym_5940.le
    · exact le_rfl
  have h_step_13787 : ∀ i : Fin s, len (S i) (auxDef_7834 κ n) ≤ η := fun i => hη ▸
    le_of_finset_lem_123 aux_sym_8186 hN.le ⟨_, MvpolyNnrealNs.aux_mem_lem_134⟩ (finset_subset_lem_10 i) (by linarith [top i])
      fun l hl => of_mvpoly_lem_137 hn hy (eq_of_mvpoly_finset_lem_9 z ρ u i l hl)
  have aux_sym_10652 : ∀ i j : Fin s, j < i → len (S i) (S j) ≤ η := fun i j h => by
    rw [hη]
    refine le_of_finset_lem_123 aux_sym_8186 hN.le ⟨_, MvpolyNnrealNs.aux_mem_lem_194 j⟩ (finset_subset_lem_3 h.le) ?_
      fun l hl => of_mvpoly_lem_137 hn hy (eq_of_mvpoly_finset_lem z ρ u h.le l hl)
    have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast (show (j : ℕ) + 1 ≤ i from h)
    show (3 + 2 * ((s : ℝ) - (i : ℕ))) * e + 2 * e ≤ (3 + 2 * ((s : ℝ) - (j : ℕ))) * e
    nlinarith
  have h_step_50900 : ∀ i : Fin s, len (S i) (finsetDef_76 κ n i) ≤ η := fun i => hη ▸
    le_of_mvpoly_eval_lem span hL hk hn hρ hu hp hN hy he aux_sym_8186 i (top i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i → len (S i) (auxDef_9583 κ n x j) ≤ ∑ j' ∈ Finset.range j,
      r j' + η := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero, zero_add]
      exact h_step_13787 i
    | succ j ih =>
      intro hj
      have hjs : j < s := lt_of_le_of_lt (Nat.le_of_succ_le hj) i.2
      rw [auxDef_9583, dif_pos hjs, Finset.sum_range_succ]
      refine (aux_sym_8186.inf_le _ _ _).trans ?_
      have h₁ := aux_sym_8186.triangle (S i) (S ⟨j, hjs⟩) (auxDef_14131 κ n x ⟨j, hjs⟩)
      have h₂ := aux_sym_10652 i ⟨j, hjs⟩ hj
      have h₃ : r j = _ := hrj ⟨j, hjs⟩
      have h₄ := ih (by omega)
      change _ + len (S i) (auxDef_14131 κ n x ⟨j, hjs⟩) ≤ _
      linarith
  have aux_sym_5024 : ∀ i : Fin s, r i ≤ 8 * (k : ℝ) ^ 4 * ∑ j ∈ Finset.range i,
      r j + (32 * k ^ 4 + 1 + 1 / auxDef_348 k s) * η := by
    intro i
    rw [hrj i]
    have h_step_31674 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
    have hD : len (S i) (auxDef_9583 κ n x i ⊓ finsetDef_76 κ n i ⊓ auxDef_7834 κ n) ≤
        ∑ j ∈ Finset.range i,
        r j + 3 * η := by
      linarith [aux_sym_8186.inf_le (S i) (auxDef_9583 κ n x i ⊓ finsetDef_76 κ n i) (auxDef_7834 κ n),
          aux_sym_8186.inf_le (S i) (auxDef_9583 κ n x i) (finsetDef_76 κ n i),
        h_step_13787 i, h_step_50900 i, hpre i i le_rfl]
    have h_step_54353 := aux_sym_8186.nonneg (S i) (auxDef_14131 κ n x i)
    have hsum : ((finsetDef_35 κ n x i (auxDef_9583 κ n x i)).pl.map fun f =>
        dp (finsetDef_35 κ n x i (auxDef_9583 κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
            dq i f * auxDef_11084 k s (i + 1) (x.2.2.1 i f) := by
      simp only [finsetDef_35, List.map_map, Function.comp_def, aux_sym_4142]
      exact finset_sum_eq_lem_84 _ _
    have h_step_39066 := (hR _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)).trans (add_le_add
      (sum_le_of_list_lem_2 _ _ _ (∑ j ∈ Finset.range i, r j + 3 * η + η) fun f hf => by
        obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf
        refine ⟨mul_nonneg ((aux_sym_3898.1 i f₀ (List.mem_filter.1 hf₀).2).trans_eq (aux_sym_4142 i f₀).symm)
            (le_max_left _ _),
          add_le_add hD ?_⟩
        rw [hη]
        exact le_of_finset_lem_123 aux_sym_8186 hN.le (Finset.singleton_nonempty _)
          (Finset.singleton_subset_iff.2 (finset_mem_lem_26 i i f₀)) 
          ((add_le_add le_rfl (by linarith : 2 * e ≤ 5 * e)).trans (top i))
          fun l _ => Int.ModEq.refl _) hη.ge)
    erw [hsum] at h_step_39066
    change (_ - auxDef_1037 k s (i + 1) (auxDef_12385 x i) - 2 * e) * len (S i)
        (auxDef_14131 κ n x i) ≤ _ at h_step_39066
    have h_step_8387 := aux_sym_3898.2.1 i
    have h_step_17497 := aux_sym_3898.2.2 i
    have hc1 : auxDef_10795 k s 1 * auxDef_13324 k = 20 * (k : ℝ) ^ 2 * auxDef_348 k s := by
      unfold auxDef_348; field_simp
    have hc : 20 * auxDef_348 k s ≤ auxDef_10795 k s (i + 1) * auxDef_13324 k :=
      calc 20 * auxDef_348 k s ≤ 20 * (k : ℝ) ^ 2 * auxDef_348 k s :=
            mul_le_mul_of_nonneg_right (by nlinarith) hθ.le
        _ ≤ _ := hc1 ▸ mul_le_mul_of_nonneg_right (aux_le_lem_2523 hk (by omega)) (aux_le_lem_2829 k)
    have h_step_54209 : auxDef_10795 k s (i + 1) * (k : ℝ) ^ 2 / 3 =
        auxDef_10795 k s (i + 1) * auxDef_13324 k / 2 * (8 * k ^ 4) := by
      unfold auxDef_13324; field_simp; ring
    rw [h_step_54209] at h_step_17497
    generalize ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
        dq i f * auxDef_11084 k s (i + 1) (x.2.2.1 i f) = S₀
      at h_step_39066 h_step_8387 h_step_17497
    generalize len (S i) (auxDef_14131 κ n x i) = X at h_step_39066 h_step_54353
    generalize ∑ j ∈ Finset.range i, r j = aux_sym_10453 at h_step_39066 h_step_31674
    generalize auxDef_10795 k s (i + 1) * auxDef_13324 k = c at hc h_step_8387 h_step_17497
    have h₁ : c / 2 * X ≤ (S₀ - auxDef_1037 k s (i + 1) (auxDef_12385 x i) - 2 * e) * X :=
      mul_le_mul_of_nonneg_right (by nlinarith) h_step_54353
    have h₂ : S₀ * (aux_sym_10453 + 3 * η + η) ≤ c / 2 * (8 * k ^ 4) * (aux_sym_10453 + 3 * η + η) :=
      mul_le_mul_of_nonneg_right h_step_17497 (by linarith)
    have h₃ : η ≤ c / 2 * (1 / auxDef_348 k s * η) := by
      rw [← mul_assoc, mul_one_div]
      exact le_mul_of_one_le_left aux_sym_5940.le ((one_le_div hθ).2 (by linarith))
    have h₄ : X ≤ 8 * k ^ 4 * (aux_sym_10453 + 3 * η + η) + 1 / auxDef_348 k s * η :=
      le_of_mul_le_mul_left (a := c / 2) (by rw [mul_add, ← mul_assoc]; linarith) (by linarith)
    linarith
  have hB : 0 < (32 * (k : ℝ) ^ 4 + 1 + 1 / auxDef_348 k s) * η := by positivity
  have aux_sym_3431 := finset_sum_le_lem_25 hr0 (by positivity) hB.le (fun j hj => aux_sym_5024 ⟨j, hj⟩) s le_rfl
  have one := Finset.single_le_sum (fun j _ => hr0 j) (Finset.mem_range.2 i.2)
  have last : (8 * (k : ℝ) ^ 4 + 2) ^ s * ((32 * k ^ 4 + 1 + 1 / auxDef_348 k s) * η) ≤ 1 := by
    rw [← mul_assoc, hη, mul_one_div, div_le_one h_step_12408]
    exact aux_sym_4685
  have := hrj i
  change len (S i) (auxDef_14131 κ n x i) < 1
  linarith

end aux_sym_4781.AuxNs6241
