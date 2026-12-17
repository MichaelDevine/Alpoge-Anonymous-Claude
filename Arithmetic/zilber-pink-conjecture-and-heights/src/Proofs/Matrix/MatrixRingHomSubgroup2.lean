import Proofs.IntermediateField.IntermediateFieldMatrixDetLe9
import Proofs.Prime.PrimeMod18
import Proofs.IntermediateField.IntermediateFieldMatrixRingHomMem2

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.aux_sym_9015
open Matrix aux_sym_6671.AuxNs6498 aux_sym_1752 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 aux_sym_6671.AuxNs462.T
open aux_sym_4702 (aux_sym_6157 AuxNs895 Is aux_sym_10576)
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {ε : m.κ ≃ Fin (C.r 3)} {W : aux_sym_1752 D C s K}
  {ψ : W.F ≃+* T.F} {i : Fin (C.r 3)} {M p : ℕ} {b : W.F} {x : T.X} {y y' : aux_sym_3583 D.n ℝ} {B : Subgroup T.G} {V : ValuationSubring ℂ}
  {l N : ℕ} {H : aux_sym_7836.AuxNs4060 s.N l} (A : W.AuxNs5052 H N)
theorem aux_lem_10071 {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (aux_sym_939 : aux_sym_7922.auxDef_3080) (star : aux_sym_7922.auxDef_13006) (aux_sym_1028 : aux_sym_7922.primeComplexDef_21) (aux_sym_8261 : AuxNs64.aux_sym_2654) (aux_sym_1168 : aux_sym_3000.aux_sym_10087) (off : auxDef_3800) (aux_sym_3798 : auxDef_4049) (a1 : AuxNs76)
    (a3 : aux_sym_8971) (aux_sym_2620 : aux_sym_67.complexSumDef_27) (aux_sym_4002 : aux_sym_4729.M.complexDef_179 S) (all : aux_sym_4729.M.auxDef_8567 ℱ S) (aux_sym_3437 : aux_sym_4729.M.auxDef_5076 ℱ) (aux_sym_5387 : aux_sym_4729.M.coprimeDef_26 ℱ S) (aux_sym_9281 : aux_sym_4729.M.AuxNs3633 ℱ S) (aux_sym_10815 : aux_sym_4729.M.auxDef_6954 ℱ) (a2 : aux_sym_4729.M.aux_sym_10 ℱ S)
    (nm : aux_sym_4729.M.aux_sym_941 ℱ S) (aux_sym_10918 : aux_sym_4729.M.auxDef_6810 ℱ) (aux_sym_10448 : aux_sym_4729.M.aux_sym_5618 ℱ S) (aux_sym_6135 : aux_sym_4729.C.ringHomPrimeDef ℱ) : aux_sym_4729.M.aux_sym_9571 (fun R => ℱ (ℱ R)) S := by
  intro D 𝔱 T o m x R aux_sym_490 z₀ xs ε li
  have := aux_sym_10862.aux_sym_78 aux_sym_490.1.1
  have := aux_sym_490.1.2.1.1
  have aux_sym_7269 := aux_sym_490.2.1
  have is := z₀.is
  have rat := xs.aux_sym_138
  have aux_sym_1573 := aux_sym_3437 T m R z₀.aux_decl_170
  have aux_sym_4428 := aux_sym_5387 D _ 3 T o m R z₀
  have al := fun p hp n v => aux_sym_4729.M.of_prime_lem_143 (all D D R aux_sym_490.1 aux_sym_490.1) (p := p) hp v n
  have up := aux_sym_10815 T m R z₀.aux_decl_170.1
  replace a2 := a2 D _ 3 T o m R z₀ rfl
  have aux_sym_3081 := aux_sym_9281 D _ 3 R aux_sym_490.1 z₀.aux_sym_326 (aux_sym_1168 D _ 𝔱 aux_sym_7269).1 aux_sym_490.2.2.1
  replace aux_sym_4002 := aux_sym_4002 D _ 3 T o m R z₀ rfl
  have aux_sym_647 : m.AuxNs243 (aux_sym_4729.M.aux_sym_10787 R) x := xs.aux_sym_1352
  obtain ⟨s, l, H, ν, 𝒬, E₀, aux_sym_9323, aux_sym_3597⟩ := aux_sym_10918 D R aux_sym_490.1
  obtain ⟨R', _, N₀, aux_sym_1545, _, -, aux_sym_3308, aux_sym_6135⟩ := aux_sym_6135 T D o _ m is _ ε (ℱ R) s l H ν 𝒬 E₀ is li (aux_sym_10448 D _ 3 T o m R z₀) aux_sym_9323 aux_sym_3597
    (nm D _ R rfl aux_sym_490.1 3 z₀.aux_sym_326).ζ
  have sh : AuxNs3532.auxDef_10180 s H (-ν) := ⟨aux_sym_9323.aux_sym_8325.1, aux_sym_9323.aux_sym_8325.2.1, fun i => by rw [aux_sym_9323.aux_sym_8325.2.2, dotProduct_neg, neg_add_eq_sub]⟩
  have le : (aux_sym_4729.M.aux_sym_10787 R ≤ aux_sym_4729.M.aux_sym_10787 R' ∧ aux_sym_4729.M.aux_sym_10787 (ℱ R) ≤ aux_sym_4729.M.aux_sym_10787 R') ∧ aux_sym_4729.M.aux_sym_10787 (ℱ R) ≤ aux_sym_4729.M.aux_sym_10787 R' ∧ aux_sym_4729.M.aux_sym_10787 R ≤ aux_sym_4729.M.aux_sym_10787 R' := ⟨⟨aux_sym_4729.M.aux_le_lem_9066, aux_sym_4729.M.aux_le_lem_9066⟩, aux_sym_4729.M.aux_le_lem_9066, aux_sym_4729.M.aux_le_lem_9066⟩
  have k₀ : aux_sym_4729.M.aux_sym_10787 R' ≤ aux_sym_4729.M.aux_sym_10787 (ℱ (ℱ R)) := aux_sym_4729.M.aux_le_lem_9066
  obtain ⟨W, ψ, sz, t, un, aux_sym_6135⟩ := aux_sym_6135
  obtain ⟨f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991, aux_sym_2362, aux_sym_6272, aux_sym_1203⟩ := aux_sym_6135 id
  obtain ⟨g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654, aux_sym_4651, aux_sym_421, aux_sym_9160, aux_sym_712, aux_sym_8560, aux_sym_2047, aux_sym_3262⟩ := a1 D _ s _ T o m ε W ψ l H N₀ t
  obtain ⟨h1, h2⟩ := a2 s _ ε W ψ l H N₀ t le.1.2
  obtain ⟨h3, a3⟩ := a3 D _ s _ T o m ε W ψ l H N₀ t f1 f2
  have A : W.AuxNs5052 H N₀ := ⟨f1, g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654, aux_sym_4651, aux_sym_421, aux_sym_9160, aux_sym_712, aux_sym_8560, aux_sym_2047, h1, h3, f2, aux_sym_2616, h2, aux_sym_9157, aux_sym_3991, aux_sym_2362, aux_sym_6272, aux_sym_1203⟩
  clear f1 f2 aux_sym_2616 aux_sym_9157 aux_sym_3991 aux_sym_2362 aux_sym_6272 aux_sym_1203 g1 g2 aux_sym_8244 aux_sym_10718 aux_sym_1654 aux_sym_4651 aux_sym_421 aux_sym_9160 aux_sym_712 aux_sym_8560 aux_sym_2047 h1 h2 h3 aux_sym_6135
  have b := aux_sym_1028 T D D o 1 _ m ⟨1, aux_lem_5485⟩ is
  have nd : ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → aux_sym_360 p → (¬ p ∣ 3 * Nat.card (GL (Fin D.n) (ZMod 3)) ∧ ℱ R < p ∧ ℱ R < p) ∧ ℱ R < p ∧ ℱ R < p :=
    fun p hp n v => have q := not_le.1 (mt (fun h => (hp.dvd_factorial.2 h).trans aux_sym_3308) n)
      ⟨⟨((aux_sym_4729.M.aux_mem_lem_972 aux_sym_10862 R D.n three_pos :) p hp q v.V v.lt).2 3 Nat.prime_three dvd_rfl, q, q⟩, q, q⟩
  have aux_sym_2187 : ∀ d, 0 < d → AuxNs1460 (3 * d ^ 2) := fun d h => ⟨by positivity, dvd_mul_right _ _⟩
  refine ⟨s, l, H, -ν, N₀, _, W, sh, ⟨aux_sym_4729.M.aux_lem_20038 aux_sym_9323.sz.1 (aux_sym_10862.aux_sym_3 _), aux_sym_1545, k₀, sz⟩, (Nat.factorial_dvd_factorial (by omega)).trans aux_sym_3308, le.1.1, A, fun p hp n v d hd => ?_, aux_sym_3262, fun p hp n v r m₀ δ aux_sym_10943 => ?_⟩ <;>
    obtain ⟨⟨p0, p1, p2⟩, aux_sym_838, aux_sym_2364⟩ := nd p hp n v
  · obtain ⟨B, L, q, u⟩ := b.2.2.2.2 _ (aux_sym_2187 d hd.1).1 (aux_sym_2187 d hd.1).2
    exact ⟨a3 _ _ B (aux_sym_2187 d hd.1) (eq_of_prime_lem_116 hp v.lt n) L (aux_sym_939 T m _ p (aux_sym_1573 p hp p1 _ v.lt) B q (u p hp ⟨(aux_sym_2187 d hd.1).1, fun r a c =>
      (a.dvd_mul.1 c).elim (fun e => (Nat.prime_dvd_prime_iff_eq a Nat.prime_three).1 e ▸ p0) fun e => hd.2 r a (a.dvd_of_dvd_pow e)⟩)),
      aux_lem_22009 A t aux_sym_3798 fun g k => (aux_sym_4428 p hp p2 _ v.lt v.lt (al p hp aux_sym_838 v).2.1 d (hp.coprime_iff_not_dvd.2 fun e =>
        hd.2 p hp e (dvd_mul_right _ _)).symm (.inl hd) g k g (Subgroup.mem_zpowers g)).1⟩
  have aux_sym_7726 : ¬ p ∣ 3 := mt (·.mul_right _) p0
  have aux_sym_10146 := (hp.coprime_iff_not_dvd.2 aux_sym_7726).symm
  have aux_sym_4369 : ∀ (M : ℕ) B, M.Coprime p → aux_sym_7922.AuxNs5727 (D' := D) o 1 M B → m.AuxNs34 B → m.aux_sym_9612 v.V B := fun M B c L q =>
    aux_sym_10943.aux_sym_1171.aux_sym_4369 M B c q.le fun g γ h e => (L g).2 ⟨γ, h, by simpa using e⟩
  have et' : ∀ M, AuxNs1460 M → M.Coprime p → W.aux_sym_9612 v.V.toSubring M := fun M lv c =>
    let ⟨_, L, q, _⟩ := b.2.2.2.2 M lv.1 lv.2; a3 _ M _ lv (eq_of_prime_lem_116 hp v.lt n) L (aux_sym_4369 M _ c L q)
  have pr : ∀ a ∈ aux_sym_4729.M.aux_sym_10787 R', a ∈ v.V → ∃ z : ℤ, (a - z) / p ∈ v.V := fun a h k => (lt_of_prime_complex_lem hp v.lt k (aux_sym_10943.one a h k)).imp fun z =>
    un p v hp n _ (sub_mem h (intCast_mem _ z))
  refine ⟨⟨hp, fun h => (hp.dvd_mul.1 h).elim aux_sym_7726 n, aux_sym_10943.aux_sym_8218.1, pr⟩, et', fun d c => ⟨et' _ (aux_sym_2187 d (Nat.pos_of_ne_zero fun e =>
    hp.ne_one (by simpa [e] using c))) (aux_sym_10146.mul_left (c.pow_left 2)), aux_lem_22009 A t aux_sym_3798 fun g => aux_sym_10943.aux_sym_1171.iso d g c⟩, aux_sym_2804 A t aux_sym_3798 aux_sym_10943.aux_sym_1171.aux_sym_1573,
    (al p hp aux_sym_838 v).2.1, aux_sym_2759 t aux_sym_1028 aux_sym_3798 A v, aux_sym_3268 t aux_sym_1028 aux_sym_3798 A aux_sym_2620 aux_sym_10943.aux_sym_1171.aux_sym_1573 (up p hp aux_sym_2364 _ v.lt) aux_sym_4369, fun σ M i lv c => ?_,
    fun σ d α β y y' u u' _ => off D _ p v σ d α β y y' _ _ u u' aux_sym_10943.aux_sym_8218.1, fun b _ => aux_sym_81 aux_sym_10943.aux_sym_8218.2 b⟩
  have := A.fin.1
  have fx := eq_of_intermediate_field_ring_hom_lem_4 hp.ne_zero aux_sym_10943.aux_sym_8218.1 pr i
  obtain ⟨aux_sym_2634, ⟨u, mk⟩, -⟩ := aux_sym_3081 σ fun a h => fx a (le.2.1 h)
  obtain ⟨_, _, _, _, ⟨⟨pt, -⟩, -⟩, -⟩ := aux_sym_10943.aux_sym_1171.aux_sym_1028
  have cg : ∀ M : ℕ, M.Coprime p → aux_sym_2711 M (u M) 1 := fun M c => ((aux_sym_10943.aux_sym_9828.aux_sym_8097 M 0 c).2.1 aux_sym_4014 σ _ u (fun i i' => by
    simpa only [aux_lem_21797] using mem_algebraicClosure_iff.2 (((b.2.1 x).2.1 rat).2 i i'))
      (fun a h k => i a h (isIntegral_trans a k.isIntegral).isAlgebraic) (aux_sym_7285 t aux_sym_1028 pt) mk).1
  obtain ⟨B, L, q, -⟩ := b.2.2.2.2 M lv.1 lv.2
  obtain ⟨Φ, aux_sym_493, aux_sym_403, co, mv⟩ := aux_sym_4002 σ _ _ u M B (fun a h => fx a (le.2.2 h)) mk lv.1 L q (cg _ (aux_sym_10146.mul_left c))
  exact ⟨_, _, u, mk, cg M c, fun Ψ act _ _ => aux_sym_8025 A t aux_sym_3798 aux_sym_8261 aux_sym_10943.aux_sym_1171.aux_sym_1573 lv L q aux_sym_2634 mk (cg _ (aux_sym_10146.mul_left c)) aux_sym_493 mv (fun f h =>
    (star T m _ p aux_sym_10943.aux_sym_1171.aux_sym_1573 B σ Φ x q (aux_sym_4369 M B c L q) aux_sym_493 (fun a k h => i a h k) aux_sym_403 co pt rat (mv x x u (by rwa [aux_lem_21797])
      (cg _ (aux_sym_10146.mul_left c)) fun k => (fx _ (le.2.2 (aux_sym_647 k))).symm) f h).imp_right And.left) pt act⟩
end aux_sym_6671.aux_sym_2206.aux_sym_9015
