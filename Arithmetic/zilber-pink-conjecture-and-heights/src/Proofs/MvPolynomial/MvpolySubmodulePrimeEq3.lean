import Proofs.MvPolynomial.MvpolyPrimeLog3
import Proofs.WittVector.WittMvpolyFinrankLt2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514.AuxNs3032
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

variable [AuxNs32]

section lists

theorem sum_eq_of_list_lem_21 {α : Type} (L : List α) (w c : α → ℝ) (D : ℝ) (h : ∀ f ∈ L, c f = D) :
    (L.map fun f => w f * c f).sum = (L.map w).sum * D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun f hf => h f (List.mem_cons_of_mem a hf)), h a (by simp), add_mul]

theorem sum_eq_of_list_lem_20 {α : Type} (L : List α) (q : α → Bool) (a : α → ℝ) :
    ((L.filter q).map a).sum = (L.map fun f => if q f = true then a f else 0).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    by_cases hq : q h = true
    · simp [hq, ih]
    · simp [hq, ih]

theorem finset_sum_eq_lem_84 {α : Type} [Fintype α] (q : α → Bool) (a : α → ℝ) :
    (((Finset.univ : Finset α).toList.filter q).map a).sum =
      ∑ f ∈ Finset.univ.filter (fun f => q f = true), a f := by
  rw [sum_eq_of_list_lem_20, Finset.sum_filter]
  exact Finset.sum_map_toList _ _

end lists

section aux_sym_7162
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → ℤ}

theorem aux_le_lem_4641 (h1 : AuxNs335) (x x' : aux_sym_7815 (AuxNs4792 ι V)) : 0 ≤ aux_sym_8177 p dep N y x x' :=
  (h1 p dep N y x x' x').2.2.1

theorem aux_eq_zero_lem_87 (h1 : AuxNs335) {x x' : aux_sym_7815 (AuxNs4792 ι V)} (h : aux_sym_5434 p dep N y x' ≤ aux_sym_5434 p dep N y x) :
    aux_sym_8177 p dep N y x x' = 0 :=
  (h1 p dep N y x x' x').2.2.2.2.1 h

theorem aux_le_lem_8992 (h1 : AuxNs335) (x x' x'' : aux_sym_7815 (AuxNs4792 ι V)) :
    aux_sym_8177 p dep N y x x'' ≤ aux_sym_8177 p dep N y x x' + aux_sym_8177 p dep N y x' x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.1

theorem aux_le_lem_8488 (h1 : AuxNs335) (x x' x'' : aux_sym_7815 (AuxNs4792 ι V)) :
    aux_sym_8177 p dep N y x (x' ⊓ x'') ≤ aux_sym_8177 p dep N y x x' + aux_sym_8177 p dep N y x x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.2.1

theorem le_of_finset_lem_36 (h1f : primeFinsetDef_6) {v w : V} {T T' : Finset ι} {θ : ℝ} (hT : T ⊆ T')
    (hc : ∀ l ∈ T, y v l ≡ y w l [ZMOD (p : ℤ) ^ dep l]) :
    aux_sym_5434 p dep N y (.atom (.t v T θ)) ≤ aux_sym_5434 p dep N y (.atom (.t w T' θ)) := by
  show (submoduleComapDef dep _ (wittDef_21 p _ (y v)) (aux_sym_5845 T) (θ * N)).comap (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N).subtype ≤
    (submoduleComapDef dep _ (wittDef_21 p _ (y w)) (aux_sym_5845 T') (θ * N)).comap (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N).subtype
  exact Submodule.comap_mono (h1f p dep (y v) (y w) T T' (θ * N) hc hT)

theorem le_of_list_lem_3 {x₀ b : aux_sym_7815 (AuxNs4792 ι V)} {l : List (aux_sym_7815 (AuxNs4792 ι V))} (hb : b ∈ l) :
    aux_sym_5434 p dep N y (aux_sym_7815.listDef_3 x₀ l) ≤ aux_sym_5434 p dep N y b := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    change aux_sym_5434 p dep N y a ⊓ aux_sym_5434 p dep N y (aux_sym_7815.listDef_3 x₀ t) ≤ aux_sym_5434 p dep N y b
    rcases List.mem_cons.1 hb with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (ih h)

theorem sum_le_lem_289 {r : AuxNs441 ι V} {o : V} {dp : V → ι → ℝ} {R D : ℝ}
    (hR : ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * aux_sym_8177 p dep N y r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g *
        (aux_sym_8177 p dep N y r.S f.P + aux_sym_8177 p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / R)
    (hP : ∀ f ∈ r.pl, aux_sym_8177 p dep N y r.S f.P = D)
    (hz : ∀ f ∈ r.pl, aux_sym_8177 p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)) = 0) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * aux_sym_8177 p dep N y r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D + 1 / R := by
  have e : (r.pl.map fun f => dp r.z f.ϖ * f.g *
        (aux_sym_8177 p dep N y r.S f.P + aux_sym_8177 p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum =
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D :=
    sum_eq_of_list_lem_21 r.pl (fun f => dp r.z f.ϖ * f.g)
      (fun f => aux_sym_8177 p dep N y r.S f.P + aux_sym_8177 p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ))) D
      (fun f hf => by simp only [hP f hf, hz f hf, add_zero])
  rw [e] at hR
  exact hR

end aux_sym_7162

section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem aux_le_lem_7780 (hn : 0 < n) (l : aux_sym_6157 ι κ φ s) : aux_sym_2524 ι κ φ n s l ≤ n := by
  rcases l with m | c | aux_sym_9256 | aux_sym_9735 | u <;> simp [aux_sym_2524] <;> omega

theorem finset_mem_lem_26 (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : aux_sym_6157 ι κ φ s) ∈ (aux_sym_6772 κ i : Finset (aux_sym_6157 ι κ φ s)) := by
  simp [aux_sym_6772]

theorem finset_subset_lem_3 {i j : Fin s} (h : j ≤ i) : (aux_sym_6772 κ j : Finset (aux_sym_6157 ι κ φ s)) ⊆ aux_sym_6772 κ i := by
  intro l hl
  rcases l with m | c | aux_sym_9256 | ⟨j', m⟩ | u <;> simp [aux_sym_6772] at hl ⊢
  exact hl.trans h

theorem finset_subset_lem_10 (i : Fin s) : (aux_sym_7994 κ : Finset (aux_sym_6157 ι κ φ s)) ⊆ aux_sym_6772 κ i := by
  intro l hl
  rcases l with m | c | aux_sym_9256 | ⟨j', m⟩ | u <;> simp [aux_sym_6772, aux_sym_7994] at hl ⊢

def aux_sym_2991 {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) :
    aux_sym_6157 ι κ φ s → MvPolynomial (Fin d) ℤ
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, f))) => rename e (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0

def aux_sym_3289 (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) (w : ι → ℤ) :
    aux_sym_6157 ι κ φ s → ℤ
  | .inl m => w m
  | .inr (.inl c) => eval w (ρ c)
  | .inr (.inr (.inl (j, f))) => eval w (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then w m else 0
  | .inr (.inr (.inr (.inr _))) => 0

theorem eval_eq_of_mvpoly_lem_37 {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (w : ι → ℤ) (l : aux_sym_6157 ι κ φ s) :
    eval (fun a => w (e.symm a)) (aux_sym_2991 e ρ u i l) = aux_sym_3289 ρ u i w l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u' <;> simp only [aux_sym_2991, aux_sym_3289] <;> (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]

theorem eq_of_mvpoly_lem_12 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (aux_sym_1120 ι n s k + 1)) (l : aux_sym_6157 ι κ φ s) :
    aux_sym_5721 (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l = aux_sym_3289 ρ u i (fun m => (g m : ℤ)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  all_goals first
    | rfl
    | (simp only [aux_sym_5721, aux_sym_3289]; split_ifs <;> rfl)

theorem of_mvpoly_eval_lem_7 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (hρ : ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)) (l : aux_sym_6157 ι κ φ s) :
    aux_sym_3289 ρ u i z l ≡ aux_sym_5721 (s := s) (k := k) n z ρ u (.inr (.inl i)) l [ZMOD (p : ℤ) ^ n] := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  · exact Int.ModEq.refl _
  · exact Int.modEq_zero_iff_dvd.2 (hρ c)
  · exact Int.ModEq.refl _
  · simp only [aux_sym_3289, aux_sym_5721]
    split_ifs <;> exact Int.ModEq.refl _
  · exact Int.ModEq.refl _

theorem eq_of_mvpoly_finset_lem (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {i j : Fin s} (h : j ≤ i) (l : aux_sym_6157 ι κ φ s) (hl : l ∈ (aux_sym_6772 κ j : Finset (aux_sym_6157 ι κ φ s))) :
    aux_sym_5721 (s := s) (k := k) n z ρ u (.inr (.inl j)) l = aux_sym_5721 (s := s) (k := k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u'
  all_goals first
    | rfl
    | (simp [aux_sym_6772] at hl; simp [aux_sym_5721, hl, hl.trans h])

theorem eq_of_mvpoly_finset_lem_9 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (l : aux_sym_6157 ι κ φ s) (hl : l ∈ (aux_sym_7994 κ : Finset (aux_sym_6157 ι κ φ s))) :
    aux_sym_5721 (s := s) (k := k) n z ρ u (.inl ()) l = aux_sym_5721 (s := s) (k := k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u' <;> simp [aux_sym_7994] at hl <;> rfl

theorem of_mvpoly_lem_137 (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ}
    {y' : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ φ s → ℤ} (hy : AuxNs1940 p n y' (aux_sym_5721 (s := s) (k := k) n z ρ u))
    {v w : aux_sym_10993 ι s (aux_sym_1120 ι n s k)} {l : aux_sym_6157 ι κ φ s}
    (h : aux_sym_5721 (s := s) (k := k) n z ρ u v l = aux_sym_5721 (s := s) (k := k) n z ρ u w l) :
    y' v l ≡ y' w l [ZMOD (p : ℤ) ^ aux_sym_2524 ι κ φ n s l] :=
  ((hy v l).trans (by rw [h]; exact (hy w l).symm)).of_dvd (pow_dvd_pow _ (aux_le_lem_7780 hn l))

end spec

section main
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem le_of_mvpoly_lem_27 (h1f : primeFinsetDef_6) (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ φ s → ℤ}
    (hy : AuxNs1940 p n y' (aux_sym_5721 (s := s) (k := k) n z ρ u)) (i : Fin s) :
    aux_sym_5434 p (aux_sym_2524 ι κ φ n s) N y' (aux_sym_5747 (ι := ι) (φ := φ) (s := s) (k := k) κ n) ≤
      aux_sym_5434 p (aux_sym_2524 ι κ φ n s) N y' (aux_sym_10233 (ι := ι) (φ := φ) (k := k) κ n i) :=
  le_of_finset_lem_36 h1f (finset_subset_lem_10 i) (fun l hl => of_mvpoly_lem_137 hn hy (eq_of_mvpoly_finset_lem_9 z ρ u i l hl))

theorem le_of_mvpoly_lem_44 (h1f : primeFinsetDef_6) (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ φ s → ℤ}
    (hy : AuxNs1940 p n y' (aux_sym_5721 (s := s) (k := k) n z ρ u)) {i j : Fin s} (h : j ≤ i) :
    aux_sym_5434 p (aux_sym_2524 ι κ φ n s) N y' (aux_sym_10233 (ι := ι) (φ := φ) (k := k) κ n j) ≤
      aux_sym_5434 p (aux_sym_2524 ι κ φ n s) N y' (aux_sym_10233 (ι := ι) (φ := φ) (k := k) κ n i) :=
  le_of_finset_lem_36 h1f (finset_subset_lem_3 h) (fun l hl => of_mvpoly_lem_137 hn hy (eq_of_mvpoly_finset_lem z ρ u h l hl))

theorem le_of_mvpoly_eval_lem_3 (h1f : primeFinsetDef_6) (h2 : aux_sym_2246) (hL : AuxNs6177 ι κ φ n s k) (hk : 1 ≤ k)
    (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) (hp : AuxNs32.sz k < p) {N : ℝ} (hN : (AuxNs32.sz k : ℝ) ≤ N)
    {y' : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ φ s → ℤ} (hy : AuxNs1940 p n y' (aux_sym_5721 (s := s) (k := k) n z ρ u))
    (i : Fin s) :
    aux_sym_5434 p (aux_sym_2524 ι κ φ n s) N y' (aux_decl_973 (ι := ι) (φ := φ) (k := k) κ n i) ≤
      aux_sym_5434 p (aux_sym_2524 ι κ φ n s) N y' (aux_sym_10233 (ι := ι) (φ := φ) (k := k) κ n i) := by
  have hθ := hL.pos
  have hR : (0 : ℝ) < AuxNs32.sz k := by exact_mod_cast (show 0 < AuxNs32.sz k by have := AuxNs32.aux_sym_7269 k; omega)
  have h_step_7190 : (0 : ℝ) < N := lt_of_lt_of_le hR hN
  have h_step_27836 : AuxNs32.aux_sym_7090 (Fintype.card ι) n (aux_sym_3479 k s) < p := lt_trans hL.aux_sym_7090 hp
  have hM : ((k : ℕ) : ℝ) * N ≤ ((aux_sym_3479 k s : ℕ) : ℝ) * (auxDef_12410 k s * N) := by
    have h0 : (k : ℝ) / auxDef_12410 k s ≤ aux_sym_3479 k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    nlinarith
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
  intro q hq
  change (q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s)) ∈ submoduleComapDef (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p)
    (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (y' (.inr (.inl i)))) (aux_sym_5845 (aux_sym_6772 κ i)) (auxDef_12410 k s * N)
  have hQ : (q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s)) ∈ submoduleDef_45 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) 1 N :=
    aux_sym_6919.2 fun a ha => (aux_iff_lem_1151.1 q.2 a ha).le
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ, (∀ a, 0 ≤ ω a ∧ ω a ≤ AuxNs32.aux_sym_7090 (Fintype.card ι) n (aux_sym_3479 k s)) →
      (q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s)) ∈ submoduleComapDef (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p)
        (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) fun l => eval ω (aux_sym_2991 (Fintype.equivFin ι) ρ u i l)) (aux_sym_5845 (aux_sym_6772 κ i))
        (auxDef_12410 k s * N + auxDef_12410 k s * N) := by
    intro ω hω
    let g₀ : ι → Fin (aux_sym_389 ι n s k + 1) := fun m =>
      ⟨(ω (Fintype.equivFin ι m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    let g : ι → Fin (aux_sym_1120 ι n s k + 1) := auxDef_12959 g₀
    have hg : ∀ m, (g m : ℤ) = ω (Fintype.equivFin ι m) := fun m => Int.toNat_of_nonneg (hω _).1
    have h_step_22505 : ω = fun a => (g ((Fintype.equivFin ι).symm a) : ℤ) := by
      funext a
      rw [hg, Equiv.apply_symm_apply]
    have aux_sym_398 : ∀ l, eval ω (aux_sym_2991 (Fintype.equivFin ι) ρ u i l) =
        aux_sym_5721 (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l := by
      intro l
      rw [eq_of_mvpoly_lem_12, h_step_22505]
      exact eval_eq_of_mvpoly_lem_37 (Fintype.equivFin ι) ρ u i (fun m => (g m : ℤ)) l
    unfold aux_decl_973 at hq
    have hmem := le_of_list_lem_3 (p := p) (dep := aux_sym_2524 ι κ φ n s) (N := N) (y := y')
      (List.mem_map.2 ⟨g₀, by simp, rfl⟩) hq
    change (q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s)) ∈ submoduleComapDef (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p)
      (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (y' (.inr (.inr (i, g))))) (aux_sym_5845 (aux_sym_6772 κ i)) (2 * auxDef_12410 k s * N) at hmem
    have h3 := h1f p (aux_sym_2524 ι κ φ n s) (y' (.inr (.inr (i, g))))
      (fun l => eval ω (aux_sym_2991 (Fintype.equivFin ι) ρ u i l)) (aux_sym_6772 κ i) (aux_sym_6772 κ i) (2 * auxDef_12410 k s * N)
      (fun l _ => by
        show y' (.inr (.inr (i, g))) l ≡ eval ω (aux_sym_2991 (Fintype.equivFin ι) ρ u i l) [ZMOD (p : ℤ) ^ aux_sym_2524 ι κ φ n s l]
        rw [aux_sym_398]
        exact (hy _ l).of_dvd (pow_dvd_pow _ (aux_le_lem_7780 hn l))) subset_rfl hmem
    rwa [show 2 * auxDef_12410 k s * N = auxDef_12410 k s * N + auxDef_12410 k s * N by ring] at h3
  have key := h2 (Fintype.card ι) n (aux_sym_3479 k s) p h_step_27836 (aux_sym_1256.aux_sym_7932 p) (aux_sym_6157 ι κ φ s) (aux_sym_2524 ι κ φ n s)
    (aux_sym_2991 (Fintype.equivFin ι) ρ u i) k (aux_sym_6772 κ i) N (auxDef_12410 k s * N) (auxDef_12410 k s * N) q (aux_le_lem_7780 hn) aux_sym_8921
    (mul_pos hθ h_step_7190) hM hQ hgr (fun a => z ((Fintype.equivFin ι).symm a))
  refine h1f p (aux_sym_2524 ι κ φ n s) (fun l => eval (fun a => z ((Fintype.equivFin ι).symm a))
    (aux_sym_2991 (Fintype.equivFin ι) ρ u i l)) (y' (.inr (.inl i))) (aux_sym_6772 κ i) (aux_sym_6772 κ i) (auxDef_12410 k s * N)
    (fun l _ => ?_) subset_rfl key
  show eval (fun a => z ((Fintype.equivFin ι).symm a)) (aux_sym_2991 (Fintype.equivFin ι) ρ u i l) ≡
    y' (.inr (.inl i)) l [ZMOD (p : ℤ) ^ aux_sym_2524 ι κ φ n s l]
  rw [eval_eq_of_mvpoly_lem_37]
  exact ((of_mvpoly_eval_lem_7 (k := k) z ρ u i (fun c => (hρ c).2) l).trans (hy _ l).symm).of_dvd
    (pow_dvd_pow _ (aux_le_lem_7780 hn l))

end main

section aux_sym_3465

def aux_sym_6895 (k : ℕ) : ℝ := (k : ℝ) ^ 2 / (3 * aux_sym_2158 k)
def aux_sym_3783 (k s : ℕ) : ℝ := 1 / ((AuxNs32.sz k : ℝ) * (aux_sym_6769 k s 1 * aux_sym_2158 k))

private theorem aux_lt_lem_870 {k : ℕ} (hk : 1 ≤ k) : 0 < aux_sym_2158 k := by
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold aux_sym_2158
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos aux_sym_6142 2))

theorem aux_le_lem_8638 {k : ℕ} (hk : 1 ≤ k) : aux_sym_2158 k / (k : ℝ) ^ 2 ≤ 1 := by
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ aux_sym_6640
  rw [div_le_one (by linarith)]
  unfold aux_sym_2158
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

private theorem aux_lt_lem_606 {k s j : ℕ} (hk : 1 ≤ k) (hj : j ≠ 0) : 0 < aux_sym_6769 k s j := by
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold aux_sym_6769
  rw [if_neg hj]
  apply mul_pos
  · unfold aux_sym_5202
    exact div_pos one_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _) aux_sym_6142))
  · exact pow_pos (div_pos (aux_lt_lem_870 hk) (pow_pos aux_sym_6142 2)) _

theorem aux_le_lem_2523 {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : aux_sym_6769 k s 1 ≤ aux_sym_6769 k s j := by
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold aux_sym_6769
  rw [if_neg one_ne_zero, if_neg (by omega)]
  apply mul_le_mul_of_nonneg_left _ (by unfold aux_sym_5202; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (aux_lt_lem_870 hk).le (sq_nonneg _)) (aux_le_lem_8638 hk) (by omega)

end aux_sym_3465

theorem aux_sym_6475 : eval_aux := by
  intro h1 h1f h2 ι κ φ _ _ _ n s k hι hκ hφ hn hnk hL z ρ u x p _ N y' dp dq hρ hu hp hN aux_sym_4271 hy aux_sym_4142
    aux_sym_3898 hR
  have hsk := hL.le
  have hk : 1 ≤ k := by omega
  have he := aux_lt_lem_870 hk
  have hc1 : 0 < aux_sym_6769 k s 1 := aux_lt_lem_606 hk one_ne_zero
  have h_step_12408 : (0 : ℝ) < AuxNs32.sz k := by exact_mod_cast (show 0 < AuxNs32.sz k by have := AuxNs32.aux_sym_7269 k; omega)
  have hA : 0 ≤ aux_sym_6895 k := div_nonneg (sq_nonneg _) (by linarith)
  have hE : 0 ≤ aux_sym_3783 k s := (one_div_pos.2 (mul_pos h_step_12408 (mul_pos hc1 he))).le
  let r : ℕ → ℝ := fun j =>
    if h : j < s then aux_sym_8177 p (aux_sym_2524 ι κ φ n s) N y' (aux_sym_10233 κ n ⟨j, h⟩) (aux_sym_1660 κ n x ⟨j, h⟩) else 0
  have hrj : ∀ i : Fin s, r i = aux_sym_8177 p (aux_sym_2524 ι κ φ n s) N y' (aux_sym_10233 κ n i) (aux_sym_1660 κ n x i) :=
    fun i => dif_pos i.2
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact aux_le_lem_4641 h1 _ _
    · exact le_rfl
  have h_step_13787 : ∀ i : Fin s, aux_sym_8177 p (aux_sym_2524 ι κ φ n s) N y' (aux_sym_10233 κ n i) (aux_sym_5747 κ n) = 0 :=
    fun i => aux_eq_zero_lem_87 h1 (le_of_mvpoly_lem_27 h1f hn hy i)
  have aux_sym_10652 : ∀ i j : Fin s, j ≤ i → aux_sym_8177 p (aux_sym_2524 ι κ φ n s) N y' (aux_sym_10233 κ n i) (aux_sym_10233 κ n j) = 0 :=
    fun i j h => aux_eq_zero_lem_87 h1 (le_of_mvpoly_lem_44 h1f hn hy h)
  have h_step_50900 : ∀ i : Fin s, aux_sym_8177 p (aux_sym_2524 ι κ φ n s) N y' (aux_sym_10233 κ n i) (aux_decl_973 κ n i) = 0 :=
    fun i => aux_eq_zero_lem_87 h1 (le_of_mvpoly_eval_lem_3 h1f h2 hL hk hn hρ hu hp hN hy i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i →
      aux_sym_8177 p (aux_sym_2524 ι κ φ n s) N y' (aux_sym_10233 κ n i) (auxDef_7199 κ n x j) ≤ ∑ j' ∈ Finset.range j, r j' := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero]
      exact (h_step_13787 i).le
    | succ j ih =>
      intro hj
      have hi := i.2
      have hjs : j < s := by omega
      have hji : (⟨j, hjs⟩ : Fin s) ≤ i := show j ≤ (i : ℕ) by omega
      rw [auxDef_7199, dif_pos hjs, Finset.sum_range_succ]
      refine (aux_le_lem_8488 h1 _ _ _).trans ?_
      have h2' := aux_le_lem_8992 (p := p) (dep := aux_sym_2524 ι κ φ n s) (N := N) (y := y') h1 (aux_sym_10233 κ n i)
        (aux_sym_10233 κ n ⟨j, hjs⟩) (aux_sym_1660 κ n x ⟨j, hjs⟩)
      rw [aux_sym_10652 i ⟨j, hjs⟩ hji, zero_add, ← hrj] at h2'
      exact add_le_add (ih (by omega)) h2'
  have aux_sym_5024 : ∀ i : Fin s, r i ≤ aux_sym_6895 k * ∑ j ∈ Finset.range i, r j + aux_sym_3783 k s := by
    intro i
    rw [hrj i]
    have h_step_31674 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
    have hD : aux_sym_8177 p (aux_sym_2524 ι κ φ n s) N y' (aux_sym_10233 κ n i) (auxDef_7199 κ n x i ⊓ aux_decl_973 κ n i ⊓ aux_sym_5747 κ n) ≤
        ∑ j ∈ Finset.range i, r j := by
      refine (aux_le_lem_8488 h1 _ _ _).trans ?_
      rw [h_step_13787 i, add_zero]
      refine (aux_le_lem_8488 h1 _ _ _).trans ?_
      rw [h_step_50900 i, add_zero]
      exact hpre i i le_rfl
    have hD0 := aux_le_lem_4641 (p := p) (dep := aux_sym_2524 ι κ φ n s) (N := N) (y := y') h1 (aux_sym_10233 κ n i)
      (auxDef_7199 κ n x i ⊓ aux_decl_973 κ n i ⊓ aux_sym_5747 κ n)
    have h_step_54353 := aux_le_lem_4641 (p := p) (dep := aux_sym_2524 ι κ φ n s) (N := N) (y := y') h1 (aux_sym_10233 κ n i) (aux_sym_1660 κ n x i)
    have hmem : finsetDef_355 κ n x i (auxDef_7199 κ n x i) ∈ (listDef_82 ι κ φ n s k x).rules :=
      List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    have hsum : ((finsetDef_355 κ n x i (auxDef_7199 κ n x i)).pl.map fun f =>
        dp (finsetDef_355 κ n x i (auxDef_7199 κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * auxDef_2222 k s (i + 1) (x.2.2.1 i f) := by
      simp only [finsetDef_355, List.map_map, Function.comp_def, aux_sym_4142]
      exact finset_sum_eq_lem_84 _ _
    have h_step_39066 : ((∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * auxDef_2222 k s (i + 1) (x.2.2.1 i f)) - auxDef_2407 k s (i + 1) (auxDef_7742 x i)) *
          aux_sym_8177 p (aux_sym_2524 ι κ φ n s) N y' (aux_sym_10233 κ n i) (aux_sym_1660 κ n x i) ≤
        (∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * auxDef_2222 k s (i + 1) (x.2.2.1 i f)) *
          aux_sym_8177 p (aux_sym_2524 ι κ φ n s) N y' (aux_sym_10233 κ n i) (auxDef_7199 κ n x i ⊓ aux_decl_973 κ n i ⊓ aux_sym_5747 κ n) + 1 / (AuxNs32.sz k : ℝ) := by
      have h := sum_le_lem_289 (dep := aux_sym_2524 ι κ φ n s) (N := N) (y := y') (o := (.inl () : aux_sym_10993 ι s (aux_sym_1120 ι n s k)))
        (dp := dp) (R := (AuxNs32.sz k : ℝ))
        (D := aux_sym_8177 p (aux_sym_2524 ι κ φ n s) N y' (aux_sym_10233 κ n i) (auxDef_7199 κ n x i ⊓ aux_decl_973 κ n i ⊓ aux_sym_5747 κ n)) (hR _ hmem)
        (fun f hf => by obtain ⟨aux_sym_1305, -, rfl⟩ := List.mem_map.1 hf; rfl)
        (fun f hf => by
          obtain ⟨aux_sym_1305, -, rfl⟩ := List.mem_map.1 hf
          exact aux_eq_zero_lem_87 h1 (le_of_finset_lem_36 h1f (Finset.singleton_subset_iff.2 (finset_mem_lem_26 i i aux_sym_1305))
            (fun l _ => Int.ModEq.refl _)))
      rw [hsum] at h
      exact h
    have h_step_8387 := aux_sym_3898.2.1 i
    have h_step_17497 := aux_sym_3898.2.2 i
    have hS0 : 0 ≤ ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
        dq i f * auxDef_2222 k s (i + 1) (x.2.2.1 i f) :=
      Finset.sum_nonneg fun f hf => mul_nonneg (aux_sym_3898.1 i f (Finset.mem_filter.1 hf).2) (le_max_left _ _)
    have hc : aux_sym_6769 k s 1 ≤ aux_sym_6769 k s (i + 1) := aux_le_lem_2523 hk (by omega)
    have hcpos : 0 < aux_sym_6769 k s (i + 1) := aux_lt_lem_606 hk (by omega)
    have aux_sym_7719 : aux_sym_2158 k ≠ 0 := he.ne'
    have h_step_43986 : aux_sym_6769 k s 1 ≠ 0 := hc1.ne'
    have hR' : (AuxNs32.sz k : ℝ) ≠ 0 := h_step_12408.ne'
    set S0 := ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * auxDef_2222 k s (i + 1) (x.2.2.1 i f)
    set X := aux_sym_8177 p (aux_sym_2524 ι κ φ n s) N y' (aux_sym_10233 κ n i) (aux_sym_1660 κ n x i)
    set D := aux_sym_8177 p (aux_sym_2524 ι κ φ n s) N y' (aux_sym_10233 κ n i) (auxDef_7199 κ n x i ⊓ aux_decl_973 κ n i ⊓ aux_sym_5747 κ n)
    set aux_sym_10453 := ∑ j ∈ Finset.range i, r j
    set c := aux_sym_6769 k s (i + 1)
    have h3 : c * aux_sym_2158 k * X ≤ c * (k : ℝ) ^ 2 / 3 * aux_sym_10453 + 1 / (AuxNs32.sz k : ℝ) := by
      have h4 : c * aux_sym_2158 k * X ≤ (S0 - auxDef_2407 k s (i + 1) (auxDef_7742 x i)) * X :=
        mul_le_mul_of_nonneg_right (by linarith) h_step_54353
      have h5 : S0 * D ≤ c * (k : ℝ) ^ 2 / 3 * aux_sym_10453 := mul_le_mul h_step_17497 hD hD0 (by linarith)
      linarith
    have hce : 0 < c * aux_sym_2158 k := mul_pos hcpos he
    apply le_of_mul_le_mul_left ?_ hce
    have e1 : c * aux_sym_2158 k * (aux_sym_6895 k * aux_sym_10453 + aux_sym_3783 k s) = c * (k : ℝ) ^ 2 / 3 * aux_sym_10453 + c / ((AuxNs32.sz k : ℝ) * aux_sym_6769 k s 1) := by
      unfold aux_sym_6895 aux_sym_3783
      field_simp
    have e2 : 1 / (AuxNs32.sz k : ℝ) ≤ c / ((AuxNs32.sz k : ℝ) * aux_sym_6769 k s 1) := by
      rw [div_le_div_iff₀ h_step_12408 (mul_pos h_step_12408 hc1)]
      nlinarith
    rw [e1]
    linarith
  have h_step_39632 : ∀ j, j ≤ s → ∑ j' ∈ Finset.range j, r j' + aux_sym_3783 k s ≤ (aux_sym_6895 k + 2) ^ j * aux_sym_3783 k s := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjs : j < s := by omega
      have h' : r j ≤ aux_sym_6895 k * ∑ j' ∈ Finset.range j, r j' + aux_sym_3783 k s := aux_sym_5024 ⟨j, hjs⟩
      have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr0 j
      have h4 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : (0 : ℝ) ≤ aux_sym_6895 k + 2)
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [mul_nonneg hA hE]
  intro i
  have h5 := aux_sym_5024 i
  have aux_sym_10106 := h_step_39632 i (le_of_lt i.2)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
  have h7 := mul_le_mul_of_nonneg_left aux_sym_10106 (by linarith : (0 : ℝ) ≤ aux_sym_6895 k + 2)
  have h_step_16523 : aux_sym_8628 k s i / (AuxNs32.sz k : ℝ) = (aux_sym_6895 k + 2) ^ ((i : ℕ) + 1) * aux_sym_3783 k s := by
    unfold aux_sym_8628 aux_sym_6895 aux_sym_3783
    rw [mul_one_div, div_div]
    ring
  rw [h_step_16523, ← hrj i, pow_succ]
  nlinarith [mul_nonneg hA hE]

end aux_sym_5167.aux_sym_10514.AuxNs3032
