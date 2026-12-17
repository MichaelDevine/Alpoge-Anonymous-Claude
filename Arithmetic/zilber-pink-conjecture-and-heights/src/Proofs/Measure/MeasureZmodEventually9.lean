module
public import Proofs.Measure.MeasureZmodPrimeEq51
import Proofs.Measure.MeasureMatrixEventuallyMem2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs423
open aux_sym_10020

variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ} (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀)

include hA in
theorem aux_lem_14273 (a : ℕ) : AuxNs4656 d n C₀ 0 a 0 := by
  filter_upwards [eventually_lem_13, eventually_lt_lem_7] with s ht pos 𝒮 V _ _
  refine ⟨0, (IsRat.aux_sym_256 hA).mono (by linarith [ht.1]) (by simp),
    AuxNs6603.aux_lem_362 (pos.1 a).le fun p E hE => le_of_eq_of_le ?_ (pos.1 a).le⟩
  change dist _ ((𝒮 p).aux_decl_62 ((𝒮 p).T.G 0 E)) = 0
  rw [(𝒮 p).T.aux_sym_478 E hE.1, AuxNs2966.aux_eq_zero_lem_633, ← aux_sym_2804, (aux_eq_lem_3563 p.1 0).2]
  simp [aux_sym_2804]

include h₀
theorem aux_sym_5549 {j a c : ℕ} (h : AuxNs4656 d n C₀ j a c) : ∀ᶠ s : Sc in aux_decl_282, ∀ 𝒮 : AuxStruct302 A n C₀ s,
    ∃ (B : auxDef_12253 s n C₀ j) (G : A.M.F), AuxNs10 d 𝒮 B G (s.aux_sym_5656 a) (s.lam ^ c) := by
  filter_upwards [h, eventually_le_lem_2 n h₀] with s hL h_step_34073 𝒮
  set q := s.aux_decl_53 n C₀ (ex n j + 1)
  set q' := s.aux_decl_53 n C₀ (ex n j)
  have : NeZero q' := ⟨by have := s.aux_le_lem_3922 n C₀ (ex n j); omega⟩
  have hV : ∀ ω, |(aux_sym_1850 (aux_sym_271 q' 0) ω : ℝ)| ≤ q' := fun ω => by
    rw [aux_sym_1850, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (ZMod.val_lt _).le
  obtain ⟨G, hG, lift⟩ := hL 𝒮 _ (h_step_34073 _ 0 (aux_le_lem_5493 n j)) hV
  obtain ⟨I, hI⟩ := aux_exists_lem_83 hG.fin
  obtain ⟨aux_sym_7812, hX⟩ := exists_of_finset_lem_3 q (insert (aux_sym_225 q' 0) I)
  obtain ⟨B, rfl, hY⟩ := aux_lem_2581 (s.aux_le_lem_3922 n C₀ _) (s.aux_le_lem_3922 n C₀ _)
    (fun e => hX (Finset.mem_insert.2 (Or.inl e)))
  refine ⟨B, G, hG, ?_, I, hI, fun e => hX (Finset.mem_insert_of_mem e)⟩
  rw [Box.Y, hY]
  exact lift

theorem eventually_le_lem_44 : ∀ᶠ s : Sc in aux_decl_282, ∀ (𝒮 : AuxStruct302 A n C₀ s), ∀ j ≤ n, ∀ (k l : ℕ) (ε : ℝ)
    (G : A.M.F), 1 ≤ k → ε < 1 →
    AuxNs1031 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (aux_sym_1850 (aux_sym_271 (s.aux_decl_53 n C₀ k) l)) → aux_sym_2804 G ≤ 2 := by
  filter_upwards [eventually_lt_lem_8 h₀, zmod_eventually_le_lem_4 n h₀, prime_eventually_le_lem n]
    with s hP hat hG 𝒮 j hj k l ε G hk hε hL
  obtain ⟨p, hp⟩ := AuxNs6603.aux_sym_3478 hL hε hP
  obtain ⟨E, hE⟩ := hat k l hk p
  rw [← (aux_eq_lem_3563 p.1 G).2]
  linarith [hp E hE, hG (𝒮 p).T j hj E hE.1, ((𝒮 p).aux_eq_lem_14053 ((𝒮 p).T.G j E)).2,
    dist_le_lem_234 (A.auxDef_6224 p.1 G) ((𝒮 p).aux_decl_62 ((𝒮 p).T.G j E))]

include hA
theorem eventually_dist_le_lem_25 (k c : ℕ) (hk : 2 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ (𝒮 : AuxStruct302 A n C₀ s)
    {q q' : ℕ} (B : Box q q') (z : A.M.F) (R : ℝ) (aux_sym_2814 : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' →
    aux_sym_270 s q → aux_sym_270 s q' →
    IsRat d z R (s.lam ^ c) → 4 * R ≤ s.lam ^ k → (∀ p, aux_sym_34 (aux_sym_352 B.X B.Y) (aux_sym_2814 p)) →
    ∃ w, IsRat d w (s.lam ^ k) (s.lam ^ C') ∧ dist w (aux_decl_921 B.X w) ≤ s.aux_sym_1530 2 ∧
      aux_sym_2804 w ≤ 3 * aux_sym_2804 z + s.lam * s.t / 5 + 20 ∧ AuxNs6603 (s.aux_sym_1530 1) fun p =>
        let e := 3 * dist (A.auxDef_6224 p.1 z) ((𝒮 p).aux_decl_62 (aux_sym_2814 p)) + 20
        let u := aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B (aux_sym_2814 p)
        dist (B.g 6 • A.auxDef_6224 p.1 w) ((𝒮 p).aux_decl_62 (aux_decl_921 B.aux_sym_9640 u)) ≤ e ∧ aux_sym_2804 (aux_sym_10645 u) ≤ e ∧
          aux_sym_2804 (aux_sym_10645 (aux_decl_921 B.aux_sym_9640 u)) ≤ e := by
  obtain ⟨C₁, hQ⟩ := eventually_dist_le_lem_12 (n := n) hA h₀ k
  refine ⟨c + C₁ + 1, ?_⟩
  filter_upwards [eventually_lem_20, hQ, eventually_le_lem_51 1 c] with s hs hQ aux_sym_5952 𝒮 q q' B z R aux_sym_2814 hq hq' sq sq' hz hR fix
  unfold aux_sym_270 at sq sq'
  have ht := hs.aux_sym_2130
  have root : √(Real.log q + Real.log q') ≤ s.t / 10 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  obtain ⟨w, hw, hX, hn, h_step_23599⟩ := hQ 𝒮 B z R _ aux_sym_2814 hq hq' (by nlinarith) hz
    (by linarith [hs.aux_le_lem_73 k]) (by linarith) fix
  refine ⟨w, hw.mono (by linarith [hs.aux_le_lem_10110, hs.aux_sym_32 hk, hs.aux_le_lem_73 k]) ?_,
    hX.trans (hs.aux_le_lem_7423 hk), by nlinarith [hs.aux_sym_9855], h_step_23599.mono (hs.aux_le_lem_7423 (by omega)) fun _ h => h⟩
  linarith [hs.aux_lem_5955 (show c < c + C₁ + 1 by omega), hs.aux_lem_5955 (show C₁ < c + C₁ + 1 by omega),
    hs.aux_le_lem_73 (c + C₁ + 1)]

omit hA h₀ in
theorem dist_le_of_nnreal_lem_36 {p : Nat.Primes} {lam η : ℝ} (S : AuxNs2966 (p := p) (A.res p) n lam η) {q q' : ℕ}
    [NeZero q] (hq : 2 ≤ q) (B : Box q q') {u : S.W.M.F} {w : A.M.F} {j : ℕ} {δ e : ℝ} {R : ℝ≥0}
    (hw : aux_sym_740 w R) (h_step_45126 : AuxStruct242 S.T j δ (auxDef_13770 B.aux_sym_9640 (aux_decl_921 B.aux_sym_9640 u)))
    (aux_sym_3679 : dist (B.g 6 • A.auxDef_6224 p w) (S.aux_decl_62 (aux_decl_921 B.aux_sym_9640 u)) ≤ e) :
    ∃ yo, AuxStruct242 S.T j (δ + 4 * e) yo ∧ aux_sym_740 (yo B.X) R ∧
      dist (A.auxDef_6224 p w) (S.aux_decl_62 (yo B.X)) ≤ e := by
  set v := aux_decl_921 B.aux_sym_9640 u
  have aux_sym_9121 : aux_sym_34 B.aux_sym_9640 v := aux_lem_12094 B.aux_sym_9640 u
  have back : auxDef_13770 B.aux_sym_9640 v B.X = (B.g 6)⁻¹ • v := by
    have := aux_eq_lem_8032 aux_sym_9121 (B.g 6)⁻¹
    rwa [show aux_decl_574 (B.g 6)⁻¹ B.aux_sym_9640 = B.X by rw [Box.aux_sym_9640, aux_eq_lem_7773]] at this
  set r := A.auxDef_6224 p w
  have hr : r.aux_decl_133 R = r := aux_sym_740.aux_eq_lem_10710 ((aux_lem_19495 p (δ := 0)).1 hw)
  have hx : dist r (S.aux_decl_62 (auxDef_13770 B.aux_sym_9640 v B.X)) ≤ e := by
    rwa [back, AuxNs2966.aux_eq_lem_13208, ← dist_smul (B.g 6), smul_inv_smul]
  have aux_sym_10973 : ∀ x y : (A.res p).M.F, dist (x.aux_decl_133 R) (y.aux_decl_133 R) ≤ dist x y := fun x y => by
    simpa using (aux_sym_6440.of_nnreal_lem_366 R).dist_le_mul x y
  have hc : dist r (S.aux_decl_62 ((auxDef_13770 B.aux_sym_9640 v B.X).aux_decl_133 R)) ≤ e := by
    rw [AuxNs2966.eq_of_nnreal_lem_210, ← hr]
    exact (aux_sym_10973 _ _).trans (hr.symm ▸ hx)
  have move : dist (auxDef_13770 B.aux_sym_9640 v B.X) ((auxDef_13770 B.aux_sym_9640 v B.X).aux_decl_133 R) ≤ 2 * e := by
    rw [← AuxNs2966.dist_eq_lem_118 S, AuxNs2966.eq_of_nnreal_lem_210]
    linarith [dist_triangle_left (S.aux_decl_62 (auxDef_13770 B.aux_sym_9640 v B.X)) ((S.aux_decl_62 (auxDef_13770 B.aux_sym_9640 v B.X)).aux_decl_133 R) r,
      (AuxNs2966.eq_of_nnreal_lem_210 S R _) ▸ hc]
  have eqv : Eqv fun X : aux_sym_1797 → ZMod q => (auxDef_13770 B.aux_sym_9640 v X).aux_decl_133 R := fun g X hX => by
    rw [eq_of_nnreal_lem_492, h_step_45126.eqv g X hX]
  refine ⟨fun X => (auxDef_13770 B.aux_sym_9640 v X).aux_decl_133 R, ?_, of_nnreal_lem_88 R _, hc⟩
  exact (AuxStruct242.aux_sym_3679 h_step_45126 eqv (aux_lem_9040 hq _) move).mono (by linarith)

theorem aux_sym_62 (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ (𝒮 : AuxStruct302 A n C₀ s) (j : ℕ),
    j < n →
    ∀ (B : auxDef_12253 s n C₀ j) (G : A.M.F), AuxNs10 d 𝒮 B G (s.aux_sym_5656 a) (s.lam ^ c) →
    ∃ y, AuxNs343 d 𝒮 B y (s.lam ^ 2) (s.lam ^ C') (s.aux_sym_5656 a') ∧ aux_sym_2804 y ≤ s.t * s.lam := by
  obtain ⟨a₁, loc⟩ := eventually_dist_le_lem_23 n h₀ (a' + 1)
  refine ⟨a₁ + a' + 2, fun c => ?_⟩
  obtain ⟨C₁, box⟩ := zmod_eventually_le_lem hA h₀ 2
  obtain ⟨C₂, word⟩ := eventually_dist_le_lem_25 (n := n) hA h₀ 2 (c + C₁ + 2) le_rfl
  refine ⟨C₂, ?_⟩
  filter_upwards [eventually_lem_20, loc, box, word, eventually_lem_6 n h₀, zmod_eventually_le_lem_4 n h₀,
    eventually_le_lem_44 (A := A) (n := n) h₀, eventually_le_lem_51 1 (c + 1), eventually_le_lem_59 (a₁ + a' + 2), eventually_le_lem_48 1 (a' + 1)]
    with s hs loc box word small hat fld_835 aux_sym_5952 one aux_sym_1530 𝒮 j hj B G hG
  set ε := s.aux_sym_5656 (a₁ + a' + 2)
  have hl := hs.aux_sym_9855
  have hq := s.aux_le_lem_3922 n C₀ (ex n j + 1)
  have h_step_40367 : 100 ≤ s.t := by nlinarith [hs.aux_le_lem_8375, hs.aux_sym_2130]
  have e₂ := hs.aux_le_lem_7001 (show a' + 1 < a₁ + a' + 2 by omega)
  have e₃ := hs.aux_le_lem_1042 a'
  have h_step_47015 := hG.rat.smul hA s.aux_sym_9989
  rw [hs.aux_sym_9989, ← pow_succ'] at h_step_47015
  obtain ⟨z, hz, nz, aux_sym_8374⟩ := box B.X _ _ _ (aux_lem_9040 hq _) (small _ (aux_lem_7908 n j)) h_step_47015
    (by nlinarith [hs.aux_le_lem_10110, hs.aux_sym_2130]) (by linarith)
  rw [aux_eq_lem_14871, hs.aux_sym_9989] at nz
  have h_step_2443 := fld_835 𝒮 j hj.le _ B.aux_sym_4378 ε G (aux_le_lem_5493 n j)
    (by linarith [hs.aux_le_lem_10239 (show 0 < a₁ + a' + 2 by omega)]) hG.lift
  choose aux_sym_2814 fix h_step_32740 h_step_16204 using fun p => loc p (𝒮 p).W (𝒮 p).T j hj B
  obtain ⟨y, hy, aux_sym_2478, ny, ry⟩ := word 𝒮 B z _ aux_sym_2814 hq (s.aux_le_lem_3922 n C₀ _) (small _ (aux_lem_7908 n j))
    (small _ ((Nat.le_succ _).trans (aux_lem_7908 n j)))
    (hz.mono le_rfl (hs.aux_le_lem_7807 (by omega) (by omega)))
    (by nlinarith [hs.aux_le_lem_10110, hs.aux_sym_7269, hs.aux_sym_2130]) fix
  refine ⟨y, ⟨hy, aux_sym_2478, ((aux_sym_8374.aux_decl_400 hG.lift).aux_decl_400 ry).mono (by linarith [hs.aux_lt_lem_457 (a' + 1)])
    fun p hp => ?_⟩, by nlinarith [hs.aux_sym_7269]⟩
  obtain ⟨⟨h_step_6876, lift⟩, h_step_17973, h_step_53890, -⟩ := hp
  obtain ⟨E, hE⟩ := hat _ B.aux_sym_4378 (aux_le_lem_5493 n j) p
  have aux_sym_9322 : dist (A.auxDef_6224 p.1 z) ((𝒮 p).aux_decl_62 (aux_sym_2814 p)) ≤ 4 * (ε * s.lam) := by
    have a := h_step_32740 p E hE
    rw [← (𝒮 p).dist_eq_lem_118, aux_sym_7494, AuxNs2966.aux_eq_lem_1073, AuxNs2966.eq_of_nnreal_lem_250, AuxNs2966.eq_of_nnreal_lem_250,
      AuxNs2966.aux_eq_lem_12468 _ (aux_lem_9040 hq _).1, dist_comm] at a
    have b := dist_lem_19 (A.auxDef_6224 p.1 (s.aux_sym_9989 • G)) (s.aux_sym_9989 • aux_sym_9505 (A.res p.1) B.X)
      (s.aux_sym_9989 • (𝒮 p).aux_decl_62 ((𝒮 p).T.G j E)) (s.aux_sym_9989 • aux_sym_9505 (A.res p.1) B.X)
    rw [dist_self, aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem, hs.aux_sym_9989, ← aux_sym_279.eq_of_nnreal_lem_449] at b
    have c := mul_le_mul_of_nonneg_left (lift E hE) hl.le
    linarith [dist_triangle4 (A.auxDef_6224 p.1 z) (A.auxDef_6224 p.1 (s.aux_sym_9989 • G) ⊞₂ s.aux_sym_9989 • aux_sym_9505 (A.res p.1) B.X)
      (s.aux_sym_9989 • (𝒮 p).aux_decl_62 ((𝒮 p).T.G j E) ⊞₂ s.aux_sym_9989 • aux_sym_9505 (A.res p.1) B.X) ((𝒮 p).aux_decl_62 (aux_sym_2814 p))]
  have m₁ := mul_le_mul_of_nonneg_right (hs.aux_le_lem_7001 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have m₂ := mul_le_mul_of_nonneg_right e₂ hl.le
  have m₃ := mul_le_mul_of_nonneg_right e₃ hl.le
  have aux_sym_7689 : aux_sym_740 y (s.lam ^ 2).toNNReal := by
    rw [Real.coe_toNNReal _ (sq_nonneg _)]; exact hy.range
  obtain ⟨yo, sh, h_step_19319, aux_sym_8322⟩ := dist_le_of_nnreal_lem_36 (𝒮 p) hq B aux_sym_7689 (h_step_16204 p (by linarith))
    (h_step_17973.trans (show _ ≤ 32 * (ε * s.lam) by linarith))
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at h_step_19319
  exact ⟨yo, sh.mono (by linarith), h_step_19319, by linarith⟩

end aux_sym_4249.aux_sym_1256.AuxNs423
