import OMAStatements.S_mo_121944

-- Shortest-proof record for mo-121944 via Krylov cyclicity and minimal polynomial.
-- Upstream: statements/mo-121944.lean (declaration OMA.S_mo_121944.main)
-- Credit: @whomewhat

open Polynomial Matrix OMA.S_mo_121944

private abbrev A := givenMatrix
private noncomputable abbrev P : ℚ[X] := (X ^ 2 - 2 * X - 4) * (X ^ 6 + 8 * X ^ 3 - 64)

private def step (v : Fin 8 → ℤ) (i : Fin 8) : ℤ :=
  if i.val % 2 = 0 then 3 * v ⟨i.val / 2, by omega⟩ + v ⟨i.val / 2 + 4, by omega⟩
  else v ⟨i.val / 2, by omega⟩ - v ⟨i.val / 2 + 4, by omega⟩

private def e (j i : Fin 8) : ℤ := if i = j then 1 else 0

private lemma mulVec_step (v : Fin 8 → ℤ) :
    A.mulVec (fun i => (v i : ℚ)) = fun i => (step v i : ℚ) := by
  ext i
  fin_cases i <;>
    simp [step, A, givenMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;> ring

private lemma pow_mulVec_step (k : ℕ) (v : Fin 8 → ℤ) :
    (A ^ k).mulVec (fun i => (v i : ℚ)) = fun i => ((step^[k] v) i : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, mulVec_step, Function.iterate_succ_apply']

private lemma aeval_P : aeval A P = 0 := by
  have hP : P = X ^ 8 - 2 * X ^ 7 - 4 * X ^ 6 + 8 * X ^ 5 - 16 * X ^ 4 -
      32 * X ^ 3 - 64 * X ^ 2 + 128 * X + 256 := by unfold P; ring
  have hZ : ∀ j i : Fin 8,
      (step^[8] (e j)) i - 2 * (step^[7] (e j)) i - 4 * (step^[6] (e j)) i +
      8 * (step^[5] (e j)) i - 16 * (step^[4] (e j)) i - 32 * (step^[3] (e j)) i -
      64 * (step^[2] (e j)) i + 128 * (step^[1] (e j)) i + 256 * (e j) i = 0 := by decide
  ext i j
  have hcol := congrFun (congrArg (fun M : Matrix (Fin 8) (Fin 8) ℚ => M.mulVec (fun t => (e j t : ℚ)))
    (show aeval A P = A ^ 8 - 2 • A ^ 7 - 4 • A ^ 6 + 8 • A ^ 5 - 16 • A ^ 4 -
      32 • A ^ 3 - 64 • A ^ 2 + 128 • A + 256 • 1 by
        rw [hP]; simp [Algebra.smul_def, map_ofNat])) i
  have hlhs : (aeval A P).mulVec (fun t => (e j t : ℚ)) i = aeval A P i j := by
    simp [Matrix.mulVec, dotProduct, e]
  rw [hlhs] at hcol
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, pow_mulVec_step, mulVec_step] at hcol
  rw [hcol]
  have hz := congrArg (Int.cast (R := ℚ)) (hZ j i)
  push_cast at hz
  simpa using hz

private lemma no_small_annihilator (q : ℚ[X]) (hq : q ≠ 0) (hd : q.natDegree < 8) :
    aeval A q ≠ 0 := by
  intro h0
  have hv : ∑ k : Fin 8, q.coeff k.val • (fun i => ((step^[k.val] (e 0)) i : ℚ)) = 0 := by
    have h1 := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℚ => M.mulVec (fun i => (e 0 i : ℚ))) h0
    rw [Matrix.zero_mulVec, Polynomial.aeval_eq_sum_range' (n := 8) hd, ← Fin.sum_univ_eq_sum_range] at h1
    simpa [Matrix.sum_mulVec, Matrix.smul_mulVec, pow_mulVec_step] using h1
  let c := q.coeff
  have hrow : ∀ i : Fin 8,
      c 0 * ((step^[0] (e 0)) i : ℚ) + c 1 * ((step^[1] (e 0)) i : ℚ) +
      c 2 * ((step^[2] (e 0)) i : ℚ) + c 3 * ((step^[3] (e 0)) i : ℚ) +
      c 4 * ((step^[4] (e 0)) i : ℚ) + c 5 * ((step^[5] (e 0)) i : ℚ) +
      c 6 * ((step^[6] (e 0)) i : ℚ) + c 7 * ((step^[7] (e 0)) i : ℚ) = 0 := fun i => by
    have h := congrFun hv i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    rw [Fin.sum_univ_eight] at h
    exact h
  have e0 : c 0 * (1:ℤ) + c 1 * (3:ℤ) + c 2 * (9:ℤ) + c 3 * (27:ℤ) + c 4 * (90:ℤ) + c 5 * (300:ℤ) + c 6 * (1000:ℤ) + c 7 * (3200:ℤ) = 0 := hrow 0
  have e1 : c 0 * (0:ℤ) + c 1 * (1:ℤ) + c 2 * (3:ℤ) + c 3 * (9:ℤ) + c 4 * (18:ℤ) + c 5 * (60:ℤ) + c 6 * (200:ℤ) + c 7 * (800:ℤ) = 0 := hrow 1
  have e2 : c 0 * (0:ℤ) + c 1 * (0:ℤ) + c 2 * (3:ℤ) + c 3 * (9:ℤ) + c 4 * (30:ℤ) + c 5 * (60:ℤ) + c 6 * (200:ℤ) + c 7 * (640:ℤ) = 0 := hrow 2
  have e3 : c 0 * (0:ℤ) + c 1 * (0:ℤ) + c 2 * (1:ℤ) + c 3 * (3:ℤ) + c 4 * (6:ℤ) + c 5 * (12:ℤ) + c 6 * (40:ℤ) + c 7 * (160:ℤ) = 0 := hrow 3
  have e4 : c 0 * (0:ℤ) + c 1 * (0:ℤ) + c 2 * (0:ℤ) + c 3 * (9:ℤ) + c 4 * (30:ℤ) + c 5 * (100:ℤ) + c 6 * (200:ℤ) + c 7 * (640:ℤ) = 0 := hrow 4
  have e5 : c 0 * (0:ℤ) + c 1 * (0:ℤ) + c 2 * (0:ℤ) + c 3 * (3:ℤ) + c 4 * (6:ℤ) + c 5 * (20:ℤ) + c 6 * (40:ℤ) + c 7 * (160:ℤ) = 0 := hrow 5
  have e6 : c 0 * (0:ℤ) + c 1 * (0:ℤ) + c 2 * (0:ℤ) + c 3 * (3:ℤ) + c 4 * (10:ℤ) + c 5 * (20:ℤ) + c 6 * (40:ℤ) + c 7 * (128:ℤ) = 0 := hrow 6
  have e7 : c 0 * (0:ℤ) + c 1 * (0:ℤ) + c 2 * (0:ℤ) + c 3 * (1:ℤ) + c 4 * (2:ℤ) + c 5 * (4:ℤ) + c 6 * (8:ℤ) + c 7 * (32:ℤ) = 0 := hrow 7
  norm_num at e0 e1 e2 e3 e4 e5 e6 e7
  have hc : ∀ k : Fin 8, c k.val = 0 := fun k => by fin_cases k <;> linarith
  apply hq
  ext n
  by_cases hn : n < 8
  · exact hc ⟨n, hn⟩
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma eq_of_monic_dvd_deg {m g : ℚ[X]} (hm : m.Monic) (hg : g.Monic)
    (hdvd : m ∣ g) (hdeg : g.natDegree ≤ m.natDegree) : m = g := by
  obtain ⟨r, hr⟩ := hdvd
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hg.ne_zero hr
  have hdm : m.natDegree + r.natDegree = g.natDegree := by
    rw [hr, Polynomial.natDegree_mul hm.ne_zero hr0]
  have hrdeg : r.natDegree = 0 := by omega
  have hrC : r = C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hrdeg
  have hlc : r.coeff 0 = 1 := by
    have := congrArg Polynomial.leadingCoeff hr
    rw [hg.leadingCoeff, Polynomial.leadingCoeff_mul, hm.leadingCoeff, one_mul,
      Polynomial.leadingCoeff, hrdeg] at this
    exact this.symm
  rw [hr, hrC, hlc, map_one, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_121944.main := by
  have hmi : minpoly ℚ A ≠ 0 := minpoly.ne_zero (Matrix.isIntegral A)
  have hdeg8 : 8 ≤ (minpoly ℚ A).natDegree := by
    by_contra hlt
    exact no_small_annihilator _ hmi (Nat.lt_of_not_ge hlt) (minpoly.aeval ℚ A)
  have hP : P = X ^ 8 - 2 * X ^ 7 - 4 * X ^ 6 + 8 * X ^ 5 - 16 * X ^ 4 -
      32 * X ^ 3 - 64 * X ^ 2 + 128 * X + 256 := by unfold P; ring
  have hdegP : P.natDegree = 8 := by rw [hP]; compute_degree!
  have hmonP : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdegP, hP]
    simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hdegC : A.charpoly.natDegree = 8 := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hmonM : (minpoly ℚ A).Monic := minpoly.monic (Matrix.isIntegral A)
  have hMC := eq_of_monic_dvd_deg hmonM (Matrix.charpoly_monic A) (Matrix.minpoly_dvd_charpoly A) (by omega)
  have hMP := eq_of_monic_dvd_deg hmonM hmonP (minpoly.dvd ℚ A aeval_P) (by omega)
  exact hMC.symm.trans hMP
