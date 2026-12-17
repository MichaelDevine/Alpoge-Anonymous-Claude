import Proofs.MvPolynomial.MvpolyPolyMatrixEq87

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.K
open Matrix Complex aux_sym_9078
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_178 aux_sym_106 aux_sym_10798 finsetCardDef_52)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 aux_sym_4240 aux_sym_4958 aux_sym_5701 aux_sym_5800 aux_sym_6212)
open aux_sym_9078.aux_sym_6091.I (prod_mem_lem_28)
open MvPolynomial (aeval)
variable {g r M m : ℕ}

theorem aeval_eq_of_mvpoly_card_lem_4 {F : Type} [Field F] {I : aux_sym_6957 g r M m} {C X D : ℕ} {ξ : Fin m → F} {t : aux_sym_7292 g r M} (h : Is I C X ξ t)
    {Q : MvPolynomial (Fin m) ℤ} (sQ : aux_sym_4958 Q X (2 ^ X)) (hD : 2 * (X * X) + 2 * X + 1 + Fintype.card (aux_sym_3063 g r M) ≤ D)
    (b : Bool) : ∃ U, finsetDef_90 U ∧ ∀ c ∈ U, ∃ f, aux_sym_4958 f D (2 ^ D) ∧
      ξ (cond b I.u' I.u c) * aeval ξ f = cond t.isLeft 1 (ξ I.z * aeval ξ Q) ^ X := by
  classical
  have x := aux_sym_4958.X (σ := Fin m)
  rcases t with ⟨U, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, -⟩ := h
    refine ⟨U, h1, fun c hc => ⟨_, ((x (cond b I.χ' I.χ)).mul (prod_mem_lem_28 (U.erase c) (cond b I.u' I.u))).mono
      (by have := Finset.card_le_univ (U.erase c); omega) (by simpa using aux_sym_6212 D), ?_⟩⟩
    simp only [map_mul, map_prod, MvPolynomial.aeval_X]
    rw [mul_left_comm, Finset.mul_prod_erase U (fun c => ξ (cond b I.u' I.u c)) hc]
    cases b
    exacts [h2.trans (one_pow X).symm, h3.trans (one_pow X).symm]
  · obtain ⟨-, h2, h3, -, h5, -, h7, ⟨U, h_step_21241, h_step_256⟩, -⟩ := h
    refine ⟨U, h_step_21241, fun c hc => ?_⟩
    obtain ⟨e1, e2⟩ := h7 c (Finset.disjoint_left.1 h_step_256 hc)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (h3 c)
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero h2.ne'
    have := h3 (none, c₁)
    refine ⟨_, (((((x (I.u c)).pow s).mul (x (I.ρ' c))).mul ((x I.z).pow k)).mul (sQ.pow X)).mono (by omega)
      (by simpa using ((aux_sym_5701.aux_sym_5862 X).pow (le_refl X)).le (b := D) (by omega)), ?_⟩
    have aux_sym_7858 : ξ (cond b I.u' I.u c) = ξ (I.u c) := by cases b; exacts [rfl, h5 c]
    simp only [map_mul, map_pow, MvPolynomial.aeval_X, aux_sym_7858, Sum.isLeft_inr, cond_false, mul_pow]
    rw [hs, pow_succ] at e1
    have aux_sym_755 : ξ I.z ^ X = ξ I.z ^ a c * ξ I.z ^ k := by rw [← pow_add, ← hk]
    rw [aux_sym_755]
    linear_combination ξ (I.ρ' c) * ξ I.z ^ k * aeval ξ Q ^ X * e1 + ξ I.z ^ a c * ξ I.z ^ k * aeval ξ Q ^ X * e2

theorem aux_le_lem_9266 {L : ℕ} {a : AuxStruct24 (g + r)} (h : aux_sym_8115 L a) (j : Fin r) : |a (.inr (Fin.natAdd g j))| ≤ 4 * L := by
  obtain ⟨b, ⟨o, μ, h1, h2⟩, h3⟩ := h
  have : b (.inr (Fin.natAdd g j)) = μ ∨ b (.inr (Fin.natAdd g j)) = 0 := by
    have h := h2 j
    have : aux_sym_317 o j = 1 ∨ aux_sym_317 o j = 0 := by
      cases o with
      | none => exact .inr rfl
      | some p => exact ite_eq_or_eq _ _ _
    rcases this with e | e <;> rw [e] at h
    exacts [.inl (by exact_mod_cast h.trans (mul_one _)), .inr (by exact_mod_cast h.trans (mul_zero _))]
  rw [h3, abs_mul]
  rcases this with e | e <;> rw [e]
  · exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  · simp
theorem sum_le_lem_424 {L : ℕ} {a : AuxStruct24 (g + r)} (h : aux_sym_8115 L a) : ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * r := by
  simpa [mul_comm] using Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => aux_le_lem_9266 h j
theorem aux_lem_28697 {L : ℕ} {a : AuxStruct24 (g + r)} (h : aux_sym_8115 L a) (q : ℕ) : aux_sym_8115 (q * L) ((q : ℤ) • a) := by
  obtain ⟨b, ⟨o, μ, h1, h2⟩, h3⟩ := h
  refine ⟨(q : ℤ) • b, ⟨o, q * μ, ?_, fun j => by simp [h2, mul_assoc]⟩, fun j => by simp [h3, mul_left_comm]⟩
  rw [abs_mul, Nat.abs_cast, Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg q)

theorem shift {F : Type} [CommRing F] {h : ℤ} {ζ : ℤ → F} {u : AuxStruct24 (g + r) → F} (S : SumStruct3 h ζ u) (d d' : ℤ)
    {a b : AuxStruct24 (g + r)} (h1 : ∀ j, a (.inr (Fin.natAdd g j)) = b (.inr (Fin.natAdd g j)))
    (h2 : ∀ i, 2 * h * d' ∣ aux_sym_297 a i - aux_sym_297 b i) (h3 : ∀ j, d ∣ a (.inl (Fin.natAdd g j)) - b (.inl (Fin.natAdd g j))) :
    ∃ n n', u a = ζ (d * n + 2 * h * d' * n') * u b := by
  choose η hη using h2
  choose k hk using h3
  obtain ⟨n, hn⟩ := aux_eq_lem_8350 S d k (b + (2 * h) • aux_decl_220 (d' • η))
  refine ⟨n, 2 * h * d' * aux_sym_178 η + aux_sym_251 (aux_decl_220 η) b, Eq.trans (congrArg u ?_) (hn.trans ?_)⟩
  · refine aux_eq_lem_3988 (fun i => ?_) (fun i => ?_) (fun i => ?_) fun i => by simp [low, h1]
    · simpa [aux_sym_297, low, Pi.single_apply, aux_lem_32633, mul_assoc, sub_eq_iff_eq_add'] using hη (.inl i)
    · simpa [aux_sym_297, low, mul_assoc, sub_eq_iff_eq_add'] using hη (.inr i)
    · simpa [low, Pi.single_apply, sub_eq_iff_eq_add'] using hk i
  · rw [S.aux_sym_5201, ← mul_assoc, ← S.pure.aux_sym_7340, aux_sym_6397.aux_eq_lem_16489, aux_eq_lem_2012, aux_sym_6397.aux_eq_lem_6916]
    congr 2; ring

abbrev aux_sym_10649 (g r L : ℕ) := (aux_sym_6975 g → Fin (4 * L)) × (Fin r → Fin (8 * L + 1))
def aux_decl_275 {L : ℕ} (d : aux_sym_10649 g r L) : AuxStruct24 (g + r) := up (fun j => (d.2 j : ℕ) - 4 * L) + aux_decl_220 fun i => ((d.1 i : ℕ) : ℤ)
theorem aux_eq_lem_14324 {F : Type} [CommRing F] {L : ℕ} (hL : 0 < L) {ζ : ℤ → F} {u : AuxStruct24 (g + r) → F} (S : SumStruct3 (2 * (L : ℤ)) ζ u)
    {a : AuxStruct24 (g + r)} (h : aux_sym_8115 L a) : ∃ (d : aux_sym_10649 g r L) (k : ℤ), aux_sym_8115 L (aux_decl_275 d) ∧ u a = ζ k * u (aux_decl_275 d) := by
  have h0 : (0 : ℤ) < 4 * L := by omega
  have : ∀ i, ∃ b : Fin (4 * L), 2 * (2 * (L : ℤ)) * 1 ∣ aux_sym_297 a i - (b : ℕ) := fun i => by
    have p := Int.emod_nonneg (aux_sym_297 a i) h0.ne'
    have q := Int.emod_lt_of_pos (aux_sym_297 a i) h0
    refine ⟨⟨(aux_sym_297 a i % (4 * L)).toNat, by omega⟩, aux_sym_297 a i / (4 * L), ?_⟩
    rw [Int.toNat_of_nonneg p]; linear_combination -Int.emod_add_mul_ediv (aux_sym_297 a i) (4 * L)
  choose b hb using this
  have : ∀ j, ∃ c : Fin (8 * L + 1), a (.inr (Fin.natAdd g j)) = (c : ℕ) - 4 * L := fun j => by
    have := abs_le.1 (aux_le_lem_9266 h j)
    exact ⟨⟨(a (.inr (Fin.natAdd g j)) + 4 * L).toNat, by omega⟩, by simp only; omega⟩
  choose c hc using this
  have e : ∀ j, a (.inr (Fin.natAdd g j)) = aux_decl_275 (b, c) (.inr (Fin.natAdd g j)) := fun j => by simp [aux_decl_275, up, hc]
  obtain ⟨n, n', hn⟩ := shift S 1 1 e (fun i => by have := hb i; cases i <;> simpa [aux_decl_275, up, aux_sym_297] using this) fun _ => one_dvd _
  exact ⟨(b, c), _, h.imp fun _ h => ⟨h.1, fun j => e j ▸ h.2 j⟩, hn⟩

abbrev aux_sym_235 (g r M l : ℕ) := Fin (8 * M ^ 2) × (aux_sym_6975 (g + r) × aux_sym_6975 (g + r) → Fin (32 * l ^ 2))
open Classical in
def aux_sym_8248 {l : ℕ} (c₀ : aux_sym_6119 g M) (T : aux_sym_3628 (g + r)) (d : aux_sym_235 g r M l) (a : AuxStruct24 (g + r)) : ℂ := aux_sym_7288.aux_sym_9820 M ^ d.1.1 *
  aux_sym_2578 l c₀ T fun i => if ∃ j, i = .inr (Fin.natAdd g j) then a i else ((Matrix.of fun i j => ((d.2 (i, j)).1 : ℤ)) *ᵥ a) i
theorem eq_of_ring_hom_complex_lem_52 (aux_sym_6922 : ringHomComplexDef_50) (aux_sym_4960 : auxDef_1105) {l : ℕ} (lv : Lw g M) (aux_sym_7933 : 0 < l) {c₀ : aux_sym_6119 g M} {T : aux_sym_3628 (g + r)}
    (h : T ∈ aux_sym_10858 g r) (n0 : aux_sym_2832.co M T (none, c₀) ≠ 0) {σ : ℂ ≃+* ℂ} (z : σ (aux_sym_7288.aux_sym_9820 M) = aux_sym_7288.aux_sym_9820 M)
    (hr : ∀ c, σ (F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T c) = F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T c) :
    ∃ d : aux_sym_235 g r M l, ∀ a, σ (aux_sym_2578 l c₀ T a) = aux_sym_8248 c₀ T d a := by
  classical
  have M0 := aux_lt_lem_882 lv
  have aux_sym_9482 : 0 < 8 * M ^ 2 := by positivity
  have aux_sym_1102 : 0 < 32 * l ^ 2 := by positivity
  obtain ⟨u, mk, k, hk⟩ := aux_sym_6922 g r M lv σ c₀ T h T h n0 z hr
  have aux_sym_7014 : aux_sym_7288.aux_sym_9820 M ^ (8 * M ^ 2) = 1 := by rw [aux_sym_7288.aux_sym_9820]; exact_mod_cast (AuxNs2418.aux_lem_30912 aux_sym_9482).pow_eq_one
  replace hk := (hk l _ aux_sym_1102 dvd_rfl).2
  have row := mk.row (32 * l ^ 2)
  generalize u _ = A at hk row
  have aux_sym_3389 : ∀ x : ℤ, 0 ≤ x % (32 * l ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
  let d : aux_sym_6975 (g + r) × aux_sym_6975 (g + r) → Fin (32 * l ^ 2) := fun p => ⟨(A p.1 p.2 % (32 * l ^ 2 : ℕ)).toNat,
    (Int.toNat_lt (aux_sym_3389 _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩
  refine ⟨(⟨_, Nat.mod_lt k aux_sym_9482⟩, d), fun a => ?_⟩
  rw [hk, aux_sym_8248, ← pow_eq_pow_mod k aux_sym_7014]
  have cg := AuxNs2418.aux_lem_30385 (K := 32 * l ^ 2) (A := A) (B := Matrix.of fun i j => ((d (i, j)).1 : ℤ)) (fun i j => by
    rw [Matrix.sub_apply, of_apply, Int.toNat_of_nonneg (aux_sym_3389 _)]
    exact Int.dvd_self_sub_emod) a
  have e : 2 * (2 * (l : ℤ)) * (8 * l) = (32 * l ^ 2 : ℕ) := by push_cast; ring
  obtain ⟨n, n', hn⟩ := shift (aux_lem_6276 aux_sym_4960 aux_sym_7933 c₀ h n0) (32 * l ^ 2 : ℕ) (8 * l) (a := A *ᵥ a)
    (b := fun i => if ∃ j, i = .inr (Fin.natAdd g j) then a i else ((Matrix.of fun i j => ((d (i, j)).1 : ℤ)) *ᵥ a) i)
    (fun j => by rw [if_pos ⟨j, rfl⟩]; change A _ ⬝ᵥ a = _; rw [row, single_dotProduct, one_mul])
    (fun i => by
      rw [e, aux_sym_297, aux_sym_297, Function.comp_apply, Function.comp_apply, if_neg (by cases i <;> simp [aux_lem_32633])]; exact cg _)
    fun j => by rw [if_neg (by simp)]; exact cg _
  rw [hn, e, ← mul_add, aux_sym_6397.aux_eq_lem_6015 (aux_lem_6276 aux_sym_4960 aux_sym_7933 c₀ h n0).pure, aux_eq_lem_2448 aux_sym_7933, one_mul]

theorem aux_lem_14456 (aux_sym_4960 : auxDef_1105) (tr : aux_sym_10769) (aux_sym_6922 : ringHomComplexDef_50) (aut : F.auxDef_11238) : intermediateFieldFinrankCardDef_2 := by
  intro g r M m n lv
  classical
  have M0 := aux_lt_lem_882 lv
  obtain ⟨E, hE⟩ := ring_hom_complex_ne_zero_lem_4 aux_sym_4960 tr r
  let aux_sym_4598 : ℕ → ℕ := fun X => (2 * (X * X) + 2 * X + 1 + Fintype.card (aux_sym_3063 g r M) + g + X) * E
  let q := Fintype.card (aux_sym_6975 (g + r) × aux_sym_6975 (g + r))
  have aux_sym_4699 : aux_sym_5800 aux_sym_4598 := ((((((((aux_sym_5800.const 2).mul (aux_sym_5800.aux_decl_6.mul aux_sym_5800.aux_decl_6)).add ((aux_sym_5800.const 2).mul aux_sym_5800.aux_decl_6)).add (aux_sym_5800.const 1)).add
    (aux_sym_5800.const _)).add (aux_sym_5800.const g)).add aux_sym_5800.aux_decl_6).mul (aux_sym_5800.const E))
  have aux_sym_8407 := (aux_sym_5800.const 32).mul (aux_sym_5800.aux_decl_6.pow 2)
  have aux_sym_6691 := (aux_sym_5800.const (8 * M ^ 2)).mul (aux_sym_8407.pow q)
  obtain ⟨c, hc⟩ := (((((aux_sym_4699.add (aux_sym_5800.const 1)).add (aux_sym_5800.aux_decl_6.mul aux_sym_4699)).add ((((aux_sym_5800.const 2).mul aux_sym_5800.aux_decl_6).add (aux_sym_5800.const 3)).mul
    aux_sym_4699)).add aux_sym_5800.aux_decl_6).add (aux_sym_5800.aux_decl_6.mul (aux_sym_8407.mul (aux_sym_6691.mul aux_sym_6691)))).add ((aux_sym_5800.const (m + 1)).add ((aux_sym_5800.const 2).mul
      ((((aux_sym_5800.const 4).mul aux_sym_5800.aux_decl_6).pow (g + g)).mul ((((aux_sym_5800.const 8).mul aux_sym_5800.aux_decl_6).add (aux_sym_5800.const 1)).pow r))))
  refine ⟨c, ?_⟩
  rintro L _ _ _ I c₀ C t S X Z T ξ ev N G l ⟨aux_sym_5471, aux_sym_1403, ⟨Q, sQ, aux_sym_1855⟩, ty, -⟩ odd ⟨⟨s1, s2, n1, aux_sym_6544, aux_sym_3994, aux_sym_538⟩, ok⟩
  have c1 := hc X aux_sym_5471
  have c2 := hc (X + l) (by omega)
  beta_reduce at c1 c2
  have aux_sym_7933 := odd.pos
  obtain ⟨aux_sym_638, sU⟩ := ok l odd
  let w : L := cond t.isLeft 1 (T 0)
  have aux_sym_6643 : w ≠ 0 ∧ aux_sym_4240 T w 1 1 := by
    simp only [w]; cases t.isLeft
    exacts [⟨aux_sym_1403.basis.1.ne_zero 0, aux_sym_4240.aux_sym_353 0⟩, ⟨one_ne_zero, aux_sym_4240.aux_sym_62.mono zero_le_one le_rfl⟩]
  let U : Bool → AuxStruct24 (g + r) → L := fun b => cond b (G.U' l) (G.U l)
  have aux_sym_6682 : ∀ b, cond b G.T' G.T ∈ aux_sym_10858 g r ∧ aux_sym_2832.co M (cond b G.T' G.T) (none, c₀) ≠ 0 ∧
      (∀ c, G.j (ξ (cond b I.u' I.u c)) = F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) (cond b G.T' G.T) c) ∧
      ∀ a, G.j (U b a) = aux_sym_2578 l c₀ (cond b G.T' G.T) a := fun b => by
    cases b
    exacts [⟨s1, n1, fun c => (aux_sym_538 c).1, fun a => (sU a).1⟩, ⟨s2, aux_sym_6544, fun c => (aux_sym_538 c).2, fun a => (sU a).2⟩]
  have hU := fun b a (ha : aux_sym_8115 l a) => hE g M m c₀ (Dvd.dvd.trans ⟨16, rfl⟩ lv.1) M0 _ (aux_sym_6682 b).1 (aux_sym_6682 b).2.1 _ L T ξ G.j
    _ w N X _ (aux_sym_4598 X) (aux_sym_6682 b).2.2.1 aux_sym_1403.pos aux_sym_1403.le aux_sym_1403.hs aux_sym_6643.1 aux_sym_6643.2 (by omega)
    (by simpa only [← aux_sym_1855] using aeval_eq_of_mvpoly_card_lem_4 ty sQ le_rfl b) le_rfl l a _ aux_sym_7933 (sum_le_lem_424 ha) ((aux_sym_6682 b).2.2.2 a)
  generalize aux_sym_4598 X = Y at hU c1
  have aux_sym_1291 : ∀ k, G.ζ l k ∈ aux_decl_700 T := fun k => aux_sym_3096.aux_iff_lem_131.2 fun O _ => by
    obtain ⟨O, rfl⟩ := aux_sym_6397.comap_eq_of_ring_hom_lem_3 G.j O
    exact ValuationSubring.mem_comap.2 (aux_sym_638 k ▸ mem_of_complex_lem_182 aux_sym_7933 k O)
  have int : ∀ b a, aux_sym_8115 l a → ∀ e, (t.isLeft ∨ X ^ c ≤ e) → (2 * N) ^ X ^ c * T 0 ^ e * U b a ∈ aux_decl_700 T := by
    intro b a ha e he
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show Y ≤ X ^ c by omega)
    obtain ⟨k', hk'⟩ : ∃ k', T 0 ^ e = w ^ Y * T 0 ^ k' := by
      simp only [w]
      cases h : t.isLeft
      · exact ⟨e - Y, by rw [cond_false, ← pow_add]; congr 1; simp [h] at he; omega⟩
      · exact ⟨e, by simp⟩
    have := mul_mem (hU b a ha).1 (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ N)) k) (pow_mem (aux_sym_3096.aux_mem_lem_689 T 0) k'))
    convert this using 1
    rw [hk, hk']; ring
  have sub := fun l => IntermediateField.subset_adjoin (AuxNs187 T)
    (Set.range ξ ∪ Set.range (G.ζ l) ∪ G.U l '' {a | aux_sym_8115 l a} ∪ G.U' l '' {a | aux_sym_8115 l a})
  have aux_sym_1123 : ∀ E : IntermediateField (AuxNs187 T) L, w * ((2 * N) ^ Y * w ^ Y) ∈ E := fun E => by
    have : w ∈ E := by
      simp only [w]; cases t.isLeft
      exacts [E.algebraMap_mem ⟨_, aux_sym_3096.aux_sym_2301 T 0⟩, one_mem E]
    exact mul_mem this (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ N)) Y) (pow_mem this Y))
  have aux_sym_3759 : (N : L) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_1403.pos.ne'
  let x : (Fin m ⊕ Unit) ⊕ Bool × aux_sym_10649 g r l → L := Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ l 1) fun p =>
    if aux_sym_8115 l (aux_decl_275 p.2) then w * ((2 * N) ^ Y * w ^ Y * U p.1 (aux_decl_275 p.2)) else 0
  have eK : G.K l T ξ = IntermediateField.adjoin (AuxNs187 T) (Set.range x) := by
    refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.2 ?_)
    · have hx : ∀ i, x i ∈ IntermediateField.adjoin (AuxNs187 T) (Set.range x) := fun i =>
        IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
      generalize IntermediateField.adjoin (AuxNs187 T) (Set.range x) = E at hx ⊢
      have d : ∀ k a : L, k ≠ 0 → k ∈ E → k * a ∈ E → a ∈ E := fun k a h0 hk h => by
        have := mul_mem (inv_mem hk) h
        rwa [inv_mul_cancel_left₀ h0] at this
      have a1 : ∀ k, G.ζ l k ∈ E := fun k => by
        rw [show G.ζ l k = G.ζ l 1 ^ k from G.j.injective (by rw [map_zpow₀, aux_sym_638, aux_sym_638, AuxNs2418.aux_eq_lem_9779, AuxNs2418.aux_eq_lem_9779, zpow_one])]
        exact zpow_mem (hx (.inl (.inr ()))) k
      have a2 : ∀ b a, aux_sym_8115 l a → U b a ∈ E := fun b a ha => by
        obtain ⟨p, k, h1, h2⟩ := aux_eq_lem_14324 aux_sym_7933 (aux_lem_6276 aux_sym_4960 aux_sym_7933 c₀ (aux_sym_6682 b).1 (aux_sym_6682 b).2.1) ha
        rw [← aux_sym_638, ← (aux_sym_6682 b).2.2.2, ← (aux_sym_6682 b).2.2.2, ← map_mul] at h2
        have := hx (.inr (b, p))
        simp only [x, Sum.elim_inr, if_pos h1, ← mul_assoc w] at this
        rw [G.j.injective h2]
        exact mul_mem (a1 k) (d _ _ (mul_ne_zero (mul_ne_zero aux_sym_6643.1 (pow_ne_zero _ (mul_ne_zero two_ne_zero aux_sym_3759)))
          (pow_ne_zero _ aux_sym_6643.1)) (mul_assoc w _ _ ▸ aux_sym_1123 E) this)
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
      exacts [d N _ aux_sym_3759 (natCast_mem E N) (hx (.inl (.inl i))), a1 k, a2 false a ha, a2 true a ha]
    · rintro _ ⟨(i | i) | ⟨b, p⟩, rfl⟩
      · exact mul_mem (natCast_mem (G.K l T ξ) N) (sub l (.inl (.inl (.inl ⟨i, rfl⟩))))
      · exact sub l (.inl (.inl (.inr ⟨1, rfl⟩)))
      · simp only [x, Sum.elim_inr]
        split_ifs with h
        · rw [← mul_assoc]
          refine mul_mem (aux_sym_1123 (G.K l T ξ)) ?_
          cases b
          exacts [sub l (.inl (.inr ⟨_, h, rfl⟩)), sub l (.inr ⟨_, h, rfl⟩)]
        · exact zero_mem (G.K l T ξ)
  have al : Algebra.IsAlgebraic (AuxNs187 T) L := aux_sym_1403.basis.isAlgebraic_field
  have fd : FiniteDimensional (AuxNs187 T) (G.K l T ξ) :=
    eK ▸ IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  refine ⟨aux_sym_1291, fun a ha e he => ⟨int false a ha e he, int true a ha e he⟩, fd, ?_, ?_, _, inferInstance, x, ?_, eK, ?_⟩
  · have aux_sym_1102 : 0 < 32 * l ^ 2 := by positivity
    have : NeZero (32 * l ^ 2) := ⟨aux_sym_1102.ne'⟩
    have pr := AuxNs2418.aux_lem_30912 aux_sym_1102
    have aux_sym_1123 : Countable (AuxNs187 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
    have aux_sym_9065 : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (AuxNs187 T) L).trans
      (max_le Cardinal.mk_le_aleph0      le_rfl))
    let E := IntermediateField.adjoin    (AuxNs187 T) (Set.range ξ)
    let K := IntermediateField.adjoin    E (Set.range (G.ζ l) ∪ G.U l '' {a | aux_sym_8115 l a} ∪ G.U' l '' {a | aux_sym_8115 l a})
    have e : G.K l T ξ = K.restrictScalars (AuxNs187 T) := by
      rw [IntermediateField.adjoin_adjoin_left, aux_sym_9917.K, ← Set.union_assoc, ← Set.union_assoc]
    rw [e] at fd ⊢
    have h_step_28277 : FiniteDimensional (AuxNs187 T) K := fd
    have aux_sym_7216 : FiniteDimensional E K := Module.Finite.right (AuxNs187 T) E K
    have rk := AuxNs2418.aux_lem_550 (D := Fin (32 * l ^ 2) × aux_sym_235 g r M l × aux_sym_235 g r M l) K (fun ι d =>
        (∀ k h, G.j (ι ⟨G.ζ l k, h⟩)     = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
        (∀ a h, G.j (ι ⟨G.U l a, h⟩)     = aux_sym_8248 c₀ G.T d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' l a, h⟩) = aux_sym_8248 c₀ G.T' d.2.2 a)
      (fun ι => by
        obtain ⟨s, hs⟩ := AuxNs2418.ring_hom_complex_eq_lem_23 aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
        replace hs : ∀ x h, G.j (ι ⟨x,   h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
        have fx : ∀ i, s (G.j (ξ i))     = G.j (ξ i) := fun i => by
          have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
          exact (hs _ (K.algebraMap_mem  ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
        obtain ⟨d, hd⟩ := eq_of_ring_hom_complex_lem_52 aux_sym_6922 aux_sym_4960 lv aux_sym_7933 s1 n1 (σ := s) (aux_sym_3994 ▸ fx _) fun c => (aux_sym_538 c).1 ▸ fx _
        obtain ⟨d', hd'⟩ := eq_of_ring_hom_complex_lem_52      aux_sym_6922 aux_sym_4960 lv aux_sym_7933 s2 aux_sym_6544 (σ := s) (aux_sym_3994 ▸ fx _) fun c => (aux_sym_538 c).2 ▸ fx _
        obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
          rw [← map_pow, pr.pow_eq_one,  map_one])
        exact ⟨(⟨i, hi⟩, d, d'), fun     k h => by rw [hs, aux_sym_638, AuxNs2418.aux_eq_lem_9779, map_zpow₀, e],
          fun a h => by rw [hs, (sU      a).1, hd], fun a h => by rw [hs, (sU a).2, hd']⟩)
      fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
        rintro _ ((⟨k, rfl⟩ | ⟨a, _,     rfl⟩) | ⟨a, _, rfl⟩)
        exacts [G.j.injective ((h.1      _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
          G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
    refine (Module.finrank_mul_finrank   (AuxNs187 T) E K).ge.trans (le_trans ?_ (((Nat.le_add_left _ _).trans
      (Nat.le_add_right _ _)).trans      c2))
    have aux_sym_8407 : 32 * l ^ 2 ≤ 32 * (X + l) ^ 2 := by gcongr; omega
    have aux_sym_6691 : Fintype.card (aux_sym_235 g r M l) ≤ 8 * M ^ 2 * (32 * (X + l) ^ 2) ^ q := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left aux_sym_8407 _)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
    exact Nat.mul_le_mul (aux_sym_1403.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul aux_sym_8407 (Nat.mul_le_mul aux_sym_6691 aux_sym_6691)))
  · intro l' hl'
    obtain ⟨aux_sym_2547, h_step_45813⟩ := ok l' (odd.of_dvd_nat hl')
    obtain ⟨p, rfl⟩ := exists_eq_mul_left_of_dvd hl'
    have p0 : 0 < p := Nat.pos_of_mul_pos_right aux_sym_7933
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
    · exact sub _ (.inl (.inl (.inl ⟨i, rfl⟩)))
    · refine sub _ (.inl (.inl (.inr ⟨p ^ 2 * k, G.j.injective ?_⟩)))
      have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p0.ne'
      rw [aux_sym_638, aux_sym_2547, aux_sym_10798, aux_sym_10798]; congr 1; push_cast; field_simp
    · exact sub _ (.inl (.inr ⟨_, aux_lem_28697 ha p, G.j.injective (by rw [(sU _).1, (h_step_45813 _).1, aux_eq_lem_3701 p0])⟩))
    · exact sub _ (.inr ⟨_, aux_lem_28697 ha p, G.j.injective (by rw [(sU _).2, (h_step_45813 _).2, aux_eq_lem_3701 p0])⟩)
  · refine le_trans ?_ ((Nat.le_add_left _ _).trans c2)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unit]
    gcongr <;> omega
  · rintro ((i | i) | ⟨b, p⟩)
    · exact (aux_sym_1403.hs i).mono (by omega) ((aux_sym_5701.aux_sym_5862 X).le (by omega))
    · refine aux_sym_4240.mono (D := 0) (B := 1) ⟨aux_sym_1291 1, fun φ ρ _ _ => ?_⟩ (Nat.zero_le _) (aux_sym_6212 _)
      rw [pow_zero, mul_one]
      refine (norm_eq_one_of_pow_eq_one (n := 32 * l ^ 2) ?_ (by positivity)).le
      change val φ (G.ζ l 1) ^ _ = 1
      rw [← aux_sym_3096.aux_lem_531 φ (aux_sym_3096.aux_mem_lem_2043 (aux_sym_1291 1)), show G.ζ l 1 ^ (32 * l ^ 2) = 1 from G.j.injective (by
        rw [map_pow, aux_sym_638, aux_eq_lem_2448 aux_sym_7933, map_one]), aux_sym_3096.aux_lem_319]
    · simp only [x, Sum.elim_inr]
      split_ifs with h
      · exact (hU b _ h).2.mono (by omega) ((aux_sym_5701.aux_sym_5862 _).le (by omega))
      · exact aux_sym_4240.aux_sym_256 (by positivity)

end aux_sym_2832.aux_sym_7288.K
